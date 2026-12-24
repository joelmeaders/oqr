//@ requires version >= 1 && version <= 40
//@ requires mode === 1 || mode === 2 || mode === 4 || mode === 8
// The count field uses the widths for versions 1–9, 10–26 and 27–40.
//@ ensures mode === 1 ==> \result === (version <= 9 ? 10 : version <= 26 ? 12 : 14)
//@ ensures mode === 2 ==> \result === (version <= 9 ? 9 : version <= 26 ? 11 : 13)
//@ ensures mode === 4 ==> \result === (version <= 9 ? 8 : 16)
//@ ensures mode === 8 ==> \result === (version <= 9 ? 8 : version <= 26 ? 10 : 12)
export function countBits(mode: number, version: number): number {
  if (mode === 4) return version < 10 ? 8 : 16;
  const base = mode === 1 ? 10 : mode === 2 ? 9 : 8;
  return base + (version < 10 ? 0 : version < 27 ? 2 : 4);
}

//@ type code nat
//@ requires code < 8192
// Convert the 13-bit Kanji value to its two original Shift JIS bytes.
//@ ensures code < 31 * 192 ==> \result === 0x8140 + Math.floor(code / 192) * 256 + code % 192
//@ ensures code >= 31 * 192 ==> \result === 0xc140 + Math.floor(code / 192) * 256 + code % 192
//@ ensures \result >= 0x8140 && \result <= 0xebbf
export function kanjiCode(code: number): number {
  // Each group of 192 QR values occupies one 256-byte row in Shift JIS.
  const row = Math.floor(code / 192);
  const offset = code + row * 64;
  return offset + (offset < 0x1f00 ? 0x8140 : 0xc140);
}

//@ requires first >= 0 && first <= 255
// The leading one bits select the number of continuation bytes.
// Prefixes starting with 111 are reserved.
//@ ensures (\result === 0 <==> first < 128)
//@ ensures (\result === 1 <==> first >= 128 && first < 192)
//@ ensures (\result === 2 <==> first >= 192 && first < 224)
//@ ensures (\result === -1 <==> first >= 224)
export function eciTailBytes(first: number): number {
  if (first < 128) return 0;
  if (first < 192) return 1;
  if (first < 224) return 2;
  return -1;
}
