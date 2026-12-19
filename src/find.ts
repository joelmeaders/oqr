import type { BinaryImage } from "./binary.js";

/** Pixel coordinates measured right and down from the top-left of the source frame. */
export interface Point {
  readonly x: number;
  readonly y: number;
}

interface Finder {
  x: number;
  y: number;
  pitch: number;
  hits: number;
  dark: number;
}

export interface Triangle {
  origin: Finder;
  right: Finder;
  bottom: Finder;
  score: number;
}

function pitch(a: number, b: number, c: number, d: number, e: number): number {
  const unit = (a + b + c + d + e) / 7;
  const tolerance = Math.max(0.8, unit * 0.7);
  if (Math.abs(c - 3 * unit) > unit || Math.abs(a - unit) > tolerance ||
      Math.abs(b - unit) > tolerance || Math.abs(d - unit) > tolerance ||
      Math.abs(e - unit) > tolerance) return 0;
  return unit;
}

// Recenter on the middle run and check both rings along a perpendicular axis.
function cross(
  pixels: Uint8Array, offset: number, step: number, position: number, length: number, unit: number,
): { center: number; pitch: number } | null {
  const dark = pixels[offset];
  let lo = 0;
  let hi = 1;
  const min = Math.max(-position, -Math.ceil(unit * 7));
  const max = Math.min(length - position, Math.ceil(unit * 7));
  while (lo > min && pixels[offset + (lo - 1) * step] === dark) lo--;
  while (hi < max && pixels[offset + hi * step] === dark) hi++;
  const center = position + (lo + hi) / 2;
  const middle = hi - lo;
  let start = lo;
  let end = hi;
  while (lo > min && pixels[offset + (lo - 1) * step] !== dark) lo--;
  while (hi < max && pixels[offset + hi * step] !== dark) hi++;
  const left = start - lo;
  const right = hi - end;
  start = lo;
  end = hi;
  while (lo > min && pixels[offset + (lo - 1) * step] === dark) lo--;
  while (hi < max && pixels[offset + hi * step] === dark) hi++;
  if (left === 0 || right === 0 || start === lo || end === hi) return null;
  const measured = pitch(start - lo, left, middle, right, hi - end);
  return measured > unit * 0.5 && measured < unit * 2 ? { center, pitch: measured } : null;
}

function finders({ pixels, width, height }: BinaryImage): Finder[] {
  const found: Finder[] = [];
  const stride = Math.max(1, Math.floor(height / 480));
  for (let y = 0; y < height; y += stride) {
    const row = y * width;
    let a = 0, b = 0, c = 0, d = 0;
    let start = 0;
    for (let end = 1; end <= width; end++) {
      if (end < width && pixels[row + end] === pixels[row + start]) continue;
      const e = end - start;
      start = end;
      const unit = a ? pitch(a, b, c, d, e) : 0;
      const x = Math.floor(end - e - d - c / 2);
      a = b; b = c; c = d; d = e;
      if (!unit) continue;
      const vertical = cross(pixels, row + x, width, y, height, unit);
      if (!vertical) continue;
      const offset = Math.floor(vertical.center) * width + x;
      const horizontal = cross(pixels, offset, 1, x, width, unit);
      if (!horizontal) continue;

      const dark = pixels[offset];
      const cx = horizontal.center;
      const cy = vertical.center;
      const size = (vertical.pitch + horizontal.pitch) / 2;
      const match = found.find(f => f.dark === dark &&
        Math.abs(f.x - cx) < size && Math.abs(f.y - cy) < size);
      if (match) {
        match.hits++;
        match.x += (cx - match.x) / match.hits;
        match.y += (cy - match.y) / match.hits;
        match.pitch += (size - match.pitch) / match.hits;
      } else if (found.length < 512) {
        found.push({ x: cx, y: cy, pitch: size, hits: 1, dark });
      }
    }
  }
  // A real finder has two more rings through its diagonals. Weight these
  // confirmations heavily to outrank accidental runs in dense data regions.
  for (const f of found) {
    const x = Math.floor(f.x);
    const y = Math.floor(f.y);
    const offset = y * width + x;
    for (const sign of [-1, 1]) {
      const before = Math.min(y, sign === 1 ? x : width - x - 1);
      const after = Math.min(height - y - 1, sign === 1 ? width - x - 1 : x);
      if (cross(pixels, offset, width + sign, before, before + after + 1, f.pitch * 0.75)) {
        f.hits *= 3;
      }
    }
  }
  return found.sort((a, b) => b.hits - a.hits).slice(0, 24);
}

export function triangles(image: BinaryImage): Triangle[] {
  const candidates = finders(image);
  const groups: Triangle[] = [];
  for (const origin of candidates) {
    for (let i = 0; i < candidates.length; i++) {
      const a = candidates[i];
      if (origin === a || origin.dark !== a.dark) continue;
      const ax = a.x - origin.x;
      const ay = a.y - origin.y;
      const width = Math.hypot(ax, ay);
      if (width < 7 * origin.pitch) continue;
      for (let j = i + 1; j < candidates.length; j++) {
        const b = candidates[j];
        if (origin === b || origin.dark !== b.dark) continue;
        const bx = b.x - origin.x;
        const by = b.y - origin.y;
        const height = Math.hypot(bx, by);
        const ratio = width / height;
        if (height < 7 * origin.pitch || ratio < 0.5 || ratio > 2) continue;
        const skew = Math.abs(ax * bx + ay * by) / (width * height);
        if (skew > 0.55) continue;
        const spread = Math.max(origin.pitch, a.pitch, b.pitch) / Math.min(origin.pitch, a.pitch, b.pitch);
        if (spread > 2.5) continue;
        const confidence = Math.cbrt(origin.hits * a.hits * b.hits);
        const score = (1 + skew + Math.abs(Math.log(ratio))) * spread / confidence;
        const clockwise = ax * by > ay * bx;
        groups.push({ origin, right: clockwise ? a : b, bottom: clockwise ? b : a, score });
      }
    }
  }
  return groups.sort((a, b) => a.score - b.score).slice(0, 12);
}
