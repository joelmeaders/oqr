import assert from "node:assert/strict";
import { test } from "node:test";
import Blocks from "qrcode/lib/core/error-correction-code.js";
import Level from "qrcode/lib/core/error-correction-level.js";
import ReedSolomonEncoder from "qrcode/lib/core/reed-solomon-encoder.js";
import { getSymbolTotalCodewords } from "qrcode/lib/core/utils.js";
import { divide, multiply, powerOfTwo } from "../dist/qr-field.js";
import { locator, repair, syndromes } from "../dist/reed-solomon.js";

// Form the full carryless product first, then divide by the QR polynomial.
function polynomialProduct(a, b) {
  let product = 0;
  for (let bit = 0; bit < 8; bit++) {
    if (b & (1 << bit)) product ^= a << bit;
  }
  for (let bit = 14; bit >= 8; bit--) {
    if (product & (1 << bit)) product ^= 0x11d << (bit - 8);
  }
  return product;
}

test("the compiled QR field agrees with polynomial arithmetic for every byte", () => {
  let power = 1;
  const cycle = new Set();
  for (let i = 0; i < 510; i++) {
    assert.equal(powerOfTwo(i), power);
    if (i < 255) cycle.add(power);
    power = polynomialProduct(power, 2);
  }
  assert.equal(cycle.size, 255);
  assert.ok(!cycle.has(0));
  for (let a = 0; a < 256; a++) {
    for (let b = 0; b < 256; b++) {
      assert.equal(multiply(a, b), polynomialProduct(a, b), `multiply ${a}, ${b}`);
      if (b !== 0) {
        const quotient = divide(a, b);
        assert.ok(Number.isInteger(quotient) && quotient >= 0 && quotient <= 255);
        assert.equal(polynomialProduct(quotient, b), a, `divide ${a}, ${b}`);
      }
    }
  }
});

test("the repair syndrome check uses each transmission position at every QR root", () => {
  const powers = new Uint8Array(255);
  powers[0] = 1;
  for (let i = 1; i < powers.length; i++) powers[i] = polynomialProduct(powers[i - 1], 2);
  const block = new Uint8Array(255);
  const roots = 30;
  for (let degree = 0; degree < block.length; degree++) {
    const position = block.length - 1 - degree;
    const coefficient = 1 + degree * 37 % 255;
    block[position] = coefficient;
    const expected = Uint8Array.from({ length: roots }, (_, root) =>
      polynomialProduct(coefficient, powers[root * degree % 255]));
    assert.deepEqual(syndromes(block, roots), expected, `codeword index ${position}`);
    block[position] = 0;
  }
});

test("repairs data and parity at the correction limit of each QR block shape", () => {
  const shapes = new Map();
  for (let version = 1; version <= 40; version++) {
    for (const letter of "LMQH") {
      const count = Blocks.getBlocksCount(version, Level[letter]);
      const parity = Blocks.getTotalCodewordsCount(version, Level[letter]) / count;
      const average = getSymbolTotalCodewords(version) / count;
      for (const size of [Math.floor(average), Math.ceil(average)]) {
        shapes.set(`${size}:${parity}`, [size, parity]);
      }
    }
  }
  for (const [size, parity] of shapes.values()) {
    const data = Uint8Array.from({ length: size - parity }, (_, i) => 71 * i + size);
    const encoded = new ReedSolomonEncoder(parity).encode(data);
    const expected = Uint8Array.of(...data, ...encoded);
    const actual = expected.slice();
    const radius = Math.floor(parity / 2);
    // Alternate between data and parity. The short blocks still have enough
    // data positions for the number of errors assigned to them.
    for (let i = 0; i < radius; i++) {
      const position = i % 2 === 0 ? i / 2 : size - (i + 1) / 2;
      actual[position] ^= (37 * i + size) % 255 + 1;
    }
    assert.ok(repair(actual, parity), `length ${size}, parity ${parity}`);
    assert.deepEqual(actual, expected);
  }
});

test("recovers a full-radius correction even when the first 14 syndromes cancel", () => {
  // A version 40-H short block has 15 data bytes and 30 parity bytes.
  const parity = 30;
  const data = Uint8Array.from({ length: 15 }, (_, i) => 13 + 19 * i);
  const expected = Uint8Array.of(...data, ...new ReedSolomonEncoder(parity).encode(data));
  const received = expected.slice();
  const positions = Array.from({ length: 15 }, (_, i) => Math.floor(i * (received.length - 1) / 14));
  const fieldPower = (base, exponent) => {
    let result = 1;
    for (let i = 0; i < exponent; i++) result = polynomialProduct(result, base);
    return result;
  };
  const points = positions.map(position => fieldPower(2, received.length - 1 - position));
  const expectedLocator = new Uint8Array(points.length + 1);
  expectedLocator[0] = 1;
  for (const [i, point] of points.entries()) {
    // These interpolation weights cancel the first t - 1 moments for t errors.
    const denominator = points.reduce((product, other) =>
      other === point ? product : polynomialProduct(product, point ^ other), 1);
    received[positions[i]] ^= fieldPower(denominator, 254);
    for (let j = i; j >= 0; j--) expectedLocator[j + 1] ^= polynomialProduct(expectedLocator[j], point);
  }
  const observed = syndromes(received, parity);
  assert.deepEqual(observed.slice(0, 14), new Uint8Array(14));
  assert.equal(observed[14], 1);
  assert.deepEqual(locator(observed), expectedLocator);
  assert.ok(repair(received, parity));
  assert.deepEqual(received, expected);
});

test("leaves the received block intact when repair rejects it", () => {
  const data = Uint8Array.from({ length: 122 }, (_, i) => 19 * i + 41);
  const parity = 30;
  const received = Uint8Array.of(...data, ...new ReedSolomonEncoder(parity).encode(data));
  // The locator has a root in the block, but its roots cannot explain all
  // the syndromes. Rejection must leave even that candidate byte untouched.
  for (const [i, magnitude] of [
    [36, 126], [55, 247], [5, 73], [17, 209], [58, 76], [90, 113], [78, 28], [96, 108],
    [93, 145], [41, 45], [145, 209], [51, 44], [46, 139], [113, 101], [16, 226], [82, 238],
  ]) received[i] ^= magnitude;
  const before = received.slice();
  assert.equal(repair(received, parity), false);
  assert.deepEqual(received, before);
});
