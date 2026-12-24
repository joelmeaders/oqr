import assert from "node:assert/strict";
import { test } from "node:test";
import Alignment from "qrcode/lib/core/alignment-pattern.js";
import Matrix from "qrcode/lib/core/bit-matrix.js";
import Blocks from "qrcode/lib/core/error-correction-code.js";
import Level from "qrcode/lib/core/error-correction-level.js";
import Mask from "qrcode/lib/core/mask-pattern.js";
import Mode from "qrcode/lib/core/mode.js";
import ReedSolomonEncoder from "qrcode/lib/core/reed-solomon-encoder.js";
import { getSymbolTotalCodewords } from "qrcode/lib/core/utils.js";
import { binarize } from "../dist/binary.js";
import { recoverData } from "../dist/blocks.js";
import { closestFormat } from "../dist/format.js";
import { alignmentCenters, interleavedIndex, masked } from "../dist/layout.js";
import { luminance } from "../dist/luminance.js";
import { countBits, eciTailBytes, kanjiCode } from "../dist/segments.js";

// Check the compiled JavaScript against the encoder and independent definitions
// on the finite domains where the Lean proofs use mathematical integers.
test("the decoder reverses every mask at every possible module coordinate", () => {
  for (let mask = 0; mask < 8; mask++) {
    const pattern = new Matrix(177);
    Mask.applyMask(mask, pattern);
    for (let y = 0; y < 177; y++) {
      for (let x = 0; x < 177; x++) assert.equal(masked(x, y, mask), Boolean(pattern.get(y, x)));
    }
  }
});

test("all alignment marks and segment count widths agree with the encoder", () => {
  for (let version = 1; version <= 40; version++) {
    assert.deepEqual(alignmentCenters(version), Alignment.getRowColCoords(version));
    for (const mode of [Mode.NUMERIC, Mode.ALPHANUMERIC, Mode.BYTE, Mode.KANJI]) {
      assert.equal(countBits(mode.bit, version), Mode.getCharCountIndicator(mode, version));
    }
  }
});

test("all 160 layouts recover interleaved data at the correction limit of each block", () => {
  for (let version = 1; version <= 40; version++) {
    const total = getSymbolTotalCodewords(version);
    for (const letter of "LMQH") {
      const level = Level[letter];
      const count = Blocks.getBlocksCount(version, level);
      const parity = Blocks.getTotalCodewordsCount(version, level) / count;
      const common = Math.floor(total / count) - parity;
      const short = count - total % count;
      const encoder = new ReedSolomonEncoder(parity);
      const expected = [];
      const blocks = Array.from({ length: count }, (_, b) => {
        const length = b < short ? common : common + 1;
        const data = Uint8Array.from({ length }, (_, i) => b * 31 + i * 73 + version);
        expected.push(...data);
        const words = [...data, ...encoder.encode(data)];
        const errors = Math.floor(parity / 2);
        for (let i = 0; i < errors; i++) words[Math.floor(i * words.length / errors)] ^= i + 1;
        return words;
      });

      // Transmit data columns first, skipping missing cells, then all parity columns.
      const sent = [];
      for (let column = 0; column <= common; column++) {
        for (const [b, words] of blocks.entries()) {
          if (column >= words.length - parity) continue;
          assert.equal(interleavedIndex(b, column, count, short, common), sent.length);
          sent.push(words[column]);
        }
      }
      for (let column = 0; column < parity; column++) {
        for (const [b, words] of blocks.entries()) {
          const index = words.length - parity + column;
          assert.equal(interleavedIndex(b, index, count, short, common), sent.length);
          sent.push(words[index]);
        }
      }
      assert.equal(sent.length, total);
      assert.deepEqual(recoverData(Uint8Array.from(sent), version, letter), Uint8Array.from(expected));
    }
  }
});

test("a format must have a unique nearest distance of at most three", () => {
  assert.equal(closestFormat([]), -1);
  for (let bits = 0; bits < 16 ** 4; bits++) {
    const distances = [0, 4, 8, 12].map(shift => (bits >> shift) & 15);
    const min = Math.min(...distances);
    const first = distances.indexOf(min);
    const unique = first === distances.lastIndexOf(min);
    assert.equal(closestFormat(distances), unique && min <= 3 ? first : -1);
  }
});

test("all 13-bit Kanji values unpack to the prescribed Shift JIS rows and columns", () => {
  for (let value = 0; value < 8192; value++) {
    const offset = (Math.floor(value / 192) << 8) | (value % 192);
    assert.equal(kanjiCode(value), offset + (offset < 0x1f00 ? 0x8140 : 0xc140));
  }
});

test("all ECI prefix bytes select the continuation count from the first zero bit", () => {
  for (let byte = 0; byte < 256; byte++) {
    const prefix = byte.toString(2).padStart(8, "0").slice(0, 3);
    assert.equal(eciTailBytes(byte), prefix.indexOf("0"));
  }
});

test("all opaque RGB triples and all gray and alpha pairs round down over white", () => {
  for (let r = 0; r < 256; r++) {
    for (let g = 0; g < 256; g++) {
      for (let b = 0; b < 256; b++) assert.equal(luminance(r, g, b, 255), (r + 2 * g + b) >> 2);
    }
  }
  for (let gray = 0; gray < 256; gray++) {
    for (let a = 0; a < 256; a++) {
      assert.equal(luminance(gray, gray, gray, a), Math.floor(255 - (255 - gray) * a / 255));
    }
  }
});

test("the quarter-contrast boundary selects the local midpoint and treats equality as light", () => {
  const data = new Uint8Array(80 * 24).fill(20);
  data[0] = 0;
  data[79] = 240;
  // At the center the local minimum is 20. The three cutoffs are 120, 50 and 50.5.
  for (const [high, expected] of [[79, [1, 1, 1]], [80, [1, 0, 0]], [81, [1, 1, 0]]]) {
    data.set([49, 50, 51, high], 40);
    const { pixels } = binarize({ data, width: 80, height: 24 });
    assert.deepEqual([...pixels.subarray(40, 43)], expected);
  }
});
