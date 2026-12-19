import assert from "node:assert/strict";
import { test } from "node:test";
import QRCode from "qrcode";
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
  for (const version of [5, 10, 27]) {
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

test("preserves original Shift JIS bytes for Kanji mode", () => {
  const { modules } = QRCode.create([{ data: "漢字", mode: "kanji" }], {
    toSJISFunc: char => ({ 漢: 0x8abf, 字: 0x8e9a })[char],
  });
  const result = decodeGrid(modules.data);
  assert.equal(result?.text, "漢字");
  assert.deepEqual(result.bytes, Uint8Array.of(0x8a, 0xbf, 0x8e, 0x9a));
});

test("recovers a vertical scratch spanning interleaved blocks", () => {
  for (const [version, level] of [[5, "Q"], [10, "M"], [27, "H"], [40, "L"]]) {
    const text = "123".repeat(version * 3);
    const { modules: { data, size } } = QRCode.create(text, { version, errorCorrectionLevel: level });
    for (let y = 9; y < size; y++) data[y * size + size - 1] ^= 1;
    assert.equal(decodeGrid(data)?.text, text);
  }
});
