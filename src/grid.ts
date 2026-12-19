import { recoverData, type ErrorCorrection } from "./blocks.js";
import { parsePayload } from "./payload.js";

export interface QrPayload {
  /** Decoded segment text. Unlabelled byte segments use UTF-8 when valid, otherwise Latin-1. */
  readonly text: string;
  /** Segment bytes before text conversion. Numeric and alphanumeric use ASCII. */
  readonly bytes: Uint8Array;
  /** Standard QR version, from 1 (21 × 21 modules) to 40 (177 × 177). */
  readonly version: number;
  /** Correction level encoded in the symbol, independent of the damage observed. */
  readonly errorCorrection: ErrorCorrection;
}

export function alignmentCenters(version: number): number[] {
  if (version === 1) return [];
  const intervals = 1 + Math.floor(version / 7);
  const last = 10 + 4 * version;
  const step = version === 32 ? 26 : 2 * Math.ceil((last - 6) / (2 * intervals));
  const centers = [6];
  for (let i = intervals - 1; i >= 0; i--) centers.push(last - i * step);
  return centers;
}

function bch(value: number, generator: number): number {
  const shifted = value << (31 - Math.clz32(generator));
  let remainder = shifted;
  while (remainder && Math.clz32(remainder) <= Math.clz32(generator)) {
    remainder ^= generator << (Math.clz32(generator) - Math.clz32(remainder));
  }
  return shifted | remainder;
}

function distance(a: number, b: number): number {
  let count = 0;
  for (let bits = a ^ b; bits; bits &= bits - 1) count++;
  return count;
}

function matchesVersion(grid: Uint8Array, size: number, version: number): boolean {
  if (version < 7) return true;
  const expected = bch(version, 0x1f25);
  let a = 0;
  let b = 0;
  for (let i = 0; i < 18; i++) {
    const x = size - 11 + i % 3;
    const y = Math.floor(i / 3);
    a |= grid[y * size + x] << i;
    b |= grid[x * size + y] << i;
  }
  return distance(a, expected) <= 3 || distance(b, expected) <= 3;
}

const formats = Array.from({ length: 32 }, (_, i) => bch(i, 0x537) ^ 0x5412);

function readFormat(grid: Uint8Array, size: number): number | null {
  let a = 0;
  let b = 0;
  for (let i = 0; i < 15; i++) {
    // The first copy bends around the top-left finder and skips both timing lines.
    const x = i <= 7 ? 8 : i === 8 ? 7 : 14 - i;
    const y = i < 6 ? i : i < 8 ? i + 1 : 8;
    a |= grid[y * size + x] << i;
    b |= grid[i < 8 ? 8 * size + size - 1 - i : (size - 15 + i) * size + 8] << i;
  }
  let closest: number | null = null;
  let best = 4;
  for (let i = 0; i < formats.length; i++) {
    const errors = Math.min(distance(a, formats[i]), distance(b, formats[i]));
    if (errors < best) {
      best = errors;
      closest = i;
    } else if (errors === best) {
      closest = null;
    }
  }
  return closest;
}

function reservedModules(size: number, version: number): Uint8Array {
  const reserved = new Uint8Array(size * size);
  function mark(x: number, y: number, width: number, height: number): void {
    for (let row = y; row < y + height; row++) {
      const start = row * size + x;
      reserved.fill(1, start, start + width);
    }
  }
  mark(0, 0, 9, 9);
  mark(size - 8, 0, 8, 9);
  mark(0, size - 8, 9, 8);
  mark(6, 0, 1, size);
  mark(0, 6, size, 1);
  if (version >= 7) {
    mark(size - 11, 0, 3, 6);
    mark(0, size - 11, 6, 3);
  }
  const centers = alignmentCenters(version);
  for (const y of centers) {
    for (const x of centers) {
      if ((x === 6 && (y === 6 || y === size - 7)) || (x === size - 7 && y === 6)) continue;
      mark(x - 2, y - 2, 5, 5);
    }
  }
  return reserved;
}

function masked(x: number, y: number, mask: number): boolean {
  switch (mask) {
    case 0: return (x + y) % 2 === 0;
    case 1: return y % 2 === 0;
    case 2: return x % 3 === 0;
    case 3: return (x + y) % 3 === 0;
    case 4: return (Math.floor(x / 3) + Math.floor(y / 2)) % 2 === 0;
    case 5: return (x * y) % 6 === 0;
    case 6: return ((x * y) % 2 + (x * y) % 3) % 2 === 0;
    default: return ((x + y) % 2 + (x * y) % 3) % 2 === 0;
  }
}

function extract(grid: Uint8Array, size: number, version: number, mask: number): Uint8Array {
  const reserved = reservedModules(size, version);
  const words = new Uint8Array(grid.length >> 3);
  let bit = 0;
  let up = true;
  for (let right = size - 1; right > 0; right -= 2) {
    if (right === 6) right--; // Skip the vertical timing column.
    for (let row = 0; row < size; row++) {
      const y = up ? size - 1 - row : row;
      for (let x = right; x >= right - 1; x--) {
        const index = y * size + x;
        if (reserved[index]) continue;
        const value = grid[index] ^ Number(masked(x, y, mask));
        words[bit >> 3] |= value << (7 - (bit & 7));
        bit++;
      }
    }
    up = !up;
  }
  return words.subarray(0, bit >> 3);
}

/**
 * Read a square grid in standard orientation, with finder patterns at the top
 * left, top right and bottom left. Supply one byte per module in row-major
 * order (dark = 1, light = 0), without the quiet zone.
 * @returns The payload without image coordinates, or null for an unreadable grid.
 */
export function decodeGrid(grid: Uint8Array): QrPayload | null {
  const size = Math.sqrt(grid.length);
  const version = (size - 17) / 4;
  if (!Number.isInteger(version) || version < 1 || version > 40) return null;
  if (!matchesVersion(grid, size, version)) return null;
  const format = readFormat(grid, size);
  if (format === null) return null;
  const errorCorrection = (["M", "L", "H", "Q"] as const)[format >> 3];
  const words = extract(grid, size, version, format & 7);
  const data = recoverData(words, version, errorCorrection);
  const payload = data && parsePayload(data, version);
  return payload && { ...payload, version, errorCorrection };
}
