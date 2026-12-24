import assert from "node:assert/strict";
import { test } from "node:test";
import QRCode from "qrcode";
import Level from "qrcode/lib/core/error-correction-level.js";
import Format from "qrcode/lib/core/format-info.js";
import ReedSolomonEncoder from "qrcode/lib/core/reed-solomon-encoder.js";
import { decodeGrid } from "oqr-scanner/decode";

test("reads every Model 2 version, correction level and mask", () => {
  for (let version = 1; version <= 40; version++) {
    for (const level of "LMQH") {
      for (let maskPattern = 0; maskPattern < 8; maskPattern++) {
        const text = "V" + version + level + "-" + maskPattern;
        const { modules } = QRCode.create(text, { version, errorCorrectionLevel: level, maskPattern });
        const decoded = decodeGrid(modules.data);
        assert.equal(decoded?.text, text, text);
        assert.equal(decoded.version, version);
        assert.equal(decoded.errorCorrection, level);
        assert.deepEqual(decoded.bytes, new TextEncoder().encode(text));
      }
    }
  }
});

test("preserves leading zeros, punctuation, UTF-8 and byte segments in order", () => {
  const segments = [
    { data: "0001200345", mode: "numeric" },
    { data: "A $%*+-./:", mode: "alphanumeric" },
    { data: "Grüße 世界 🚲", mode: "byte" },
  ];
  const text = segments.map(segment => segment.data).join("");
  for (const version of [5, 9, 10, 26, 27, 40]) {
    const result = decodeGrid(QRCode.create(segments, { version }).modules.data);
    assert.equal(result?.text, text);
    assert.deepEqual(result.bytes, new TextEncoder().encode(text));
  }
  const binary = Uint8Array.of(0, 255, 128, 0, 67);
  const symbol = QRCode.create([{ data: binary, mode: "byte" }]);
  assert.deepEqual(decodeGrid(symbol.modules.data)?.bytes, binary);
});

test("restores eight damaged codewords in a version 1-H ticket and rejects a ninth", () => {
  const { modules } = QRCode.create("TEST0006", { version: 1, errorCorrectionLevel: "H" });
  const grid = modules.data.slice();
  // Each mark in the first three stripes damages a different codeword.
  for (const x of [20, 18, 16]) {
    for (const y of [20, 16, 12]) {
      grid[y * 21 + x] ^= 1;
      if (x === 16 && y === 12) break;
      assert.equal(decodeGrid(grid)?.text, "TEST0006");
    }
  }
  assert.equal(decodeGrid(grid), null);
});

test("recovers missing metadata from its second copy without changing the input", () => {
  const { modules: { size, data } } = QRCode.create("METADATA", { version: 12 });
  for (let i = 0; i < 9; i++) {
    data[8 * size + i] = 0;
    data[i * size + 8] = 0;
  }
  for (let y = 0; y < 6; y++) data.fill(0, y * size + size - 11, y * size + size - 8);
  const before = data.slice();
  assert.equal(decodeGrid(data)?.text, "METADATA");
  assert.deepEqual(data, before);
  assert.equal(decodeGrid(new Uint8Array(21 * 21)), null);
  assert.equal(decodeGrid(data.subarray(1)), null);
});

test("corrects or rejects every 15-bit format word when both copies agree", () => {
  const recoverable = new Array(1 << 15);
  const flips = [];
  for (let bits = 0; bits < recoverable.length; bits++) {
    if (bits.toString(2).replaceAll("0", "").length <= 3) flips.push(bits);
  }
  for (const level of "LMQH") {
    for (let maskPattern = 0; maskPattern < 8; maskPattern++) {
      const text = level + maskPattern;
      const options = { version: 1, errorCorrectionLevel: level, maskPattern };
      const { data } = QRCode.create(text, options).modules;
      const format = Format.getEncodedBits(Level[level], maskPattern);
      const symbol = { data, text };
      for (const damage of flips) recoverable[format ^ damage] = symbol;
    }
  }

  // The two format strips on a 21×21 symbol skip both timing lines.
  const vertical = [0, 1, 2, 3, 4, 5, 7, 8, 14, 15, 16, 17, 18, 19, 20];
  const horizontal = [20, 19, 18, 17, 16, 15, 14, 13, 7, 5, 4, 3, 2, 1, 0];
  const sample = QRCode.create("FORMAT", { version: 1 }).modules.data;
  for (let word = 0; word < recoverable.length; word++) {
    const expected = recoverable[word];
    const grid = (expected?.data ?? sample).slice();
    for (let i = 0; i < 15; i++) {
      const bit = (word >> i) & 1;
      grid[vertical[i] * 21 + 8] = bit;
      grid[8 * 21 + horizontal[i]] = bit;
    }
    const result = decodeGrid(grid);
    if (expected) assert.equal(result?.text, expected.text, "format " + word);
    else assert.equal(result, null, "format " + word);
  }
});

test("rejects equally good conflicting formats and accepts a unique closer copy", () => {
  const symbol = maskPattern => QRCode.create("FORMAT", { version: 1, maskPattern }).modules;
  const { data, size } = symbol(0);
  const other = symbol(7);
  // Replace just the format copy beside the top-right and bottom-left finders.
  for (let x = size - 8; x < size; x++) data[8 * size + x] = other.get(8, x);
  for (let y = size - 7; y < size; y++) data[y * size + 8] = other.get(y, 8);
  assert.equal(decodeGrid(data), null);
  data[8 * size + size - 1] ^= 1;
  assert.equal(decodeGrid(data)?.text, "FORMAT");
});

test("uses the explicit ECI character set even when the bytes form valid UTF-8", () => {
  // Version 1-H, mask 0. ECI 23 (Windows-1252) followed by byte segment E2 82 AC.
  const rows = [
    0x1fd67f, 0x104141, 0x17475d, 0x17585d, 0x17485d, 0x104641, 0x1fd57f,
    0x000800, 0x05d789, 0x1c1d85, 0x1cd591, 0x0a01ca, 0x18d011, 0x00142e,
    0x1fc027, 0x1053f9, 0x175fe3, 0x174dac, 0x175551, 0x1049e5, 0x1fcd97,
  ];
  const grid = Uint8Array.from(rows.map(row => row.toString(2).padStart(21, "0")).join(""), Number);
  const result = decodeGrid(grid);
  assert.equal(result?.text, "\u00e2\u201a\u00ac");
  assert.deepEqual(result.bytes, Uint8Array.of(0xe2, 0x82, 0xac));
});

// Version 1-L has one block of 19 data bytes and seven parity bytes.
// Keep the encoder's function modules and replace only the masked codewords.
function versionOnePayload(bits, damage = []) {
  assert.ok(bits.length <= 152);
  const { modules } = QRCode.create("A", { version: 1, errorCorrectionLevel: "L", maskPattern: 0 });
  const data = Uint8Array.from(bits.padEnd(152, "0").match(/.{8}/g), byte => parseInt(byte, 2));
  const words = Uint8Array.of(...data, ...new ReedSolomonEncoder(7).encode(data));
  for (const [position, error] of damage) words[position] ^= error;
  let bit = 0;
  for (const [stripe, right] of [20, 18, 16, 14, 12, 10, 8, 5, 3, 1].entries()) {
    for (let row = 0; row < 21; row++) {
      const y = stripe % 2 === 0 ? 20 - row : row;
      for (const x of [right, right - 1]) {
        if (modules.isReserved(y, x)) continue;
        const unmasked = (words[bit >> 3] >> (7 - bit % 8)) & 1;
        modules.set(y, x, unmasked ^ Number((x + y) % 2 === 0));
        bit++;
      }
    }
  }
  assert.equal(bit, words.length * 8);
  return modules.data;
}

test("repairs all single-byte errors and every three-position pattern in a version 1-L block", () => {
  const text = "FULL QR PAYLOAD!?";
  const bytes = new TextEncoder().encode(text);
  const payload = "010000010001" + Array.from(bytes, byte => byte.toString(2).padStart(8, "0")).join("");
  const check = damage => {
    const result = decodeGrid(versionOnePayload(payload, damage));
    assert.equal(result?.text, text, JSON.stringify(damage));
    assert.deepEqual(result.bytes, bytes);
  };
  for (let first = 0; first < 26; first++) {
    for (let error = 1; error <= 255; error++) check([[first, error]]);
    for (let second = first + 1; second < 26; second++) {
      for (let third = second + 1; third < 26; third++) {
        check([[first, 1 + first * 7], [second, 255 - second], [third, 1 + third * 9]]);
      }
    }
  }
});

test("keeps ECI across non-byte segments and uses a later assignment for byte segments", () => {
  const byte = value => "010000000001" + value.toString(2).padStart(8, "0");
  const latin1 = "011100000011";
  const utf8 = "011100011010";
  const digit = "000100000000010111";
  const utf8Bytes = "0100000000101100001110101001";
  const result = decodeGrid(versionOnePayload(latin1 + byte(255) + digit + byte(233) + utf8 + utf8Bytes));
  assert.equal(result?.text, "ÿ7éé");
  assert.deepEqual(result.bytes, Uint8Array.of(255, 55, 233, 195, 169));
});

test("rejects malformed continuations after a valid payload without returning a partial result", () => {
  const prefix = "01000000000101000001";
  const continuations = [
    "0011",                           // Unsupported mode.
    "011111100000",                   // Reserved ECI prefix.
    "01111000000100000000" + prefix,  // Unsupported assignment 256.
    "0111110000010000000000000000" + prefix, // Unsupported assignment 65536.
    "011100011010" + "01000000000111000011", // Incomplete UTF-8 under explicit ECI.
    "010011111111",                   // Claims 255 byte values in a 19-byte block.
    "000100000000011111",             // A single decimal digit cannot be 15.
    "0010000000001111111",            // A single alphanumeric value cannot be 63.
  ];
  assert.equal(decodeGrid(versionOnePayload(prefix))?.text, "A");
  for (const continuation of continuations) {
    assert.equal(decodeGrid(versionOnePayload(prefix + continuation)), null);
  }
  // Each ECI runs out at a different field on the actual block boundary.
  for (const [bytes, eci] of [[17, "0111"], [16, "011110000000"], [15, "01111100000000000000"]]) {
    const segment = "0100" + bytes.toString(2).padStart(8, "0") + "01000001".repeat(bytes);
    assert.equal(decodeGrid(versionOnePayload(segment))?.text, "A".repeat(bytes));
    assert.equal(decodeGrid(versionOnePayload(segment + eci)), null);
  }
});

test("preserves both Shift JIS ranges at Kanji count-width boundaries", () => {
  const text = "漢字滌漾";
  for (const version of [9, 10, 26, 27]) {
    const { modules } = QRCode.create([{ data: text, mode: "kanji" }], {
      version,
      toSJISFunc: char => ({ 漢: 0x8abf, 字: 0x8e9a, 滌: 0x9ffc, 漾: 0xe040 })[char],
    });
    const result = decodeGrid(modules.data);
    assert.equal(result?.text, text);
    assert.deepEqual(result.bytes, Uint8Array.of(0x8a, 0xbf, 0x8e, 0x9a, 0x9f, 0xfc, 0xe0, 0x40));
  }
});

test("recovers a vertical scratch spanning interleaved blocks", () => {
  for (const [version, level] of [[5, "Q"], [10, "M"], [27, "H"], [40, "L"]]) {
    const text = "123".repeat(version * 3);
    const { modules: { data, size } } = QRCode.create(text, { version, errorCorrectionLevel: level });
    for (let y = 9; y < size; y++) data[y * size + size - 1] ^= 1;
    assert.equal(decodeGrid(data)?.text, text);
  }
});
