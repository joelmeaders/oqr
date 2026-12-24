import type { BinaryImage } from "./binary.js";
import type { Point, Triangle } from "./find.js";
import { decodeGrid, type QrPayload } from "./grid.js";

export interface QrResult extends QrPayload {
  /** Outer symbol corners in source pixels, clockwise from the QR top left. */
  readonly corners: readonly [Point, Point, Point, Point];
}

function pixel(image: BinaryImage, x: number, y: number): number {
  if (!(x >= 0 && x < image.width && y >= 0 && y < image.height)) return -1;
  return image.pixels[Math.floor(y) * image.width + Math.floor(x)];
}

// Measure in the direction of the other finder, so rotation does not inflate pitch.
function measure(image: BinaryImage, from: Triangle["origin"], to: Point): number {
  const length = Math.hypot(to.x - from.x, to.y - from.y);
  const dx = (to.x - from.x) / length;
  const dy = (to.y - from.y) / length;
  let span = 0;
  for (const sign of [-1, 1]) {
    let changes = 0;
    let color = from.dark;
    let radius = 0;
    while (changes < 3 && radius < 6 * from.pitch) {
      radius += 0.5;
      const value = pixel(image, from.x + dx * radius * sign, from.y + dy * radius * sign);
      if (value !== color) {
        color = value;
        changes++;
      }
    }
    if (changes !== 3) return from.pitch;
    span += radius - 0.25;
  }
  return span / 7;
}

interface Projection {
  point(x: number, y: number): Point;
  sample(x: number, y: number): number;
}

// The three finder centers define the origin and two axes. g and h encode the
// projective scale change from the origin to the ends of the two axes.
function projection(image: BinaryImage, triangle: Triangle, size: number, g: number, h: number): Projection | null {
  const { origin, right, bottom } = triangle;
  const ax = (right.x - origin.x) * (1 + g);
  const ay = (right.y - origin.y) * (1 + g);
  const bx = (bottom.x - origin.x) * (1 + h);
  const by = (bottom.y - origin.y) * (1 + h);
  const span = size - 7;
  // An affine weight reaches its minimum at a corner. A nonpositive
  // minimum puts the symbol across or behind the projection horizon.
  const far = size - 3.5;
  const minimum = span + Math.min(-3.5 * g, far * g) + Math.min(-3.5 * h, far * h);
  if (!(minimum > 0) || !Number.isFinite(minimum)) return null;
  return {
    point(x, y) {
      x -= 3.5;
      y -= 3.5;
      const weight = span + g * x + h * y;
      return {
        x: origin.x + (ax * x + bx * y) / weight,
        y: origin.y + (ay * x + by * y) / weight,
      };
    },
    sample(x, y) {
      x -= 3.5;
      y -= 3.5;
      const weight = span + g * x + h * y;
      if (!(weight > 0)) return -1;
      const value = pixel(image, origin.x + (ax * x + bx * y) / weight, origin.y + (ay * x + by * y) / weight);
      return value < 0 ? -1 : Number(value === origin.dark);
    },
  };
}

function read(proj: Projection | null, size: number): QrResult | null {
  if (!proj) return null;
  let misses = 0;
  for (let i = 8; i < size - 8; i++) {
    const expected = 1 - (i & 1);
    if (proj.sample(i + 0.5, 6.5) !== expected) misses++;
    if (proj.sample(6.5, i + 0.5) !== expected) misses++;
  }
  if (misses > (size - 16) * 0.6) return null;
  const grid = new Uint8Array(size * size);
  for (let y = 0; y < size; y++) {
    for (let x = 0; x < size; x++) {
      const value = proj.sample(x + 0.5, y + 0.5);
      if (value < 0) return null;
      grid[y * size + x] = value;
    }
  }
  const payload = decodeGrid(grid);
  if (!payload) return null;
  const corners = [proj.point(0, 0), proj.point(size, 0), proj.point(size, size), proj.point(0, size)] as const;
  if (!corners.every(({ x, y }) => Number.isFinite(x) && Number.isFinite(y))) return null;
  return { ...payload, corners };
}

// A plausible triangle should project the black rings and white gaps onto
// the same places at all three corners. Discard texture before the wider search.
function hasFinders(proj: Projection, size: number): boolean {
  let matches = 0;
  for (const [x, y] of [[3.5, 3.5], [size - 3.5, 3.5], [3.5, size - 3.5]]) {
    for (let i = -3; i <= 3; i++) {
      for (let j = -3; j <= 3; j++) {
        const expected = Math.max(Math.abs(i), Math.abs(j)) === 2 ? 0 : 1;
        if (proj.sample(x + i, y + j) === expected) matches++;
      }
    }
  }
  return matches >= 105;
}

// Search around the predicted bottom-right alignment mark. Match all five rows
// of the concentric target, not just an isolated black-white-black run.
function alignment(proj: Projection, size: number): Point | null {
  const center = size - 6.5;
  const radius = Math.min(15, Math.ceil(size / 7));
  let best = 4;
  let target: Point | null = null;
  for (let dy = -radius; dy <= radius; dy += 0.5) {
    for (let dx = -radius; dx <= radius; dx += 0.5) {
      const x = center + dx;
      const y = center + dy;
      if (proj.sample(x, y) < 0) continue;
      let score = Math.hypot(dx, dy) / radius;
      for (let j = -2; j <= 2 && score < best; j++) {
        for (let i = -2; i <= 2; i++) {
          const expected = Math.max(Math.abs(i), Math.abs(j)) === 1 ? 0 : 1;
          if (proj.sample(x + i, y + j) !== expected) score++;
        }
      }
      if (score < best) {
        best = score;
        target = { x, y };
      }
    }
  }
  if (!target) return null;
  // Refine the sub-module offset using the isolated center of the alignment mark.
  let x = 0, y = 0, count = 0;
  for (let j = -0.75; j <= 0.75; j += 0.125) {
    for (let i = -0.75; i <= 0.75; i += 0.125) {
      if (proj.sample(target.x + i, target.y + j) !== 1) continue;
      x += i;
      y += j;
      count++;
    }
  }
  return count ? proj.point(target.x + x / count, target.y + y / count) : null;
}

function aligned(image: BinaryImage, triangle: Triangle, size: number, target: Point): Projection | null {
  const { origin, right, bottom } = triangle;
  const ax = right.x - origin.x, ay = right.y - origin.y;
  const bx = bottom.x - origin.x, by = bottom.y - origin.y;
  const tx = target.x - origin.x, ty = target.y - origin.y;
  const det = ax * by - ay * bx;
  const u = (tx * by - ty * bx) / det;
  const v = (ty * ax - tx * ay) / det;
  const t = (size - 10) / (size - 7);
  const factor = (1 - 2 * t) / (t * (1 - u - v));
  const g = u * factor - 1;
  const h = v * factor - 1;
  if (Math.abs(g) > 0.7 || Math.abs(h) > 0.7 || g + h < -0.7) return null;
  return projection(image, triangle, size, g, h);
}

export function sample(image: BinaryImage, triangle: Triangle): QrResult | null {
  const { origin, right, bottom } = triangle;
  const leftPitch = measure(image, origin, right);
  const rightPitch = measure(image, right, origin);
  const topPitch = measure(image, origin, bottom);
  const bottomPitch = measure(image, bottom, origin);
  const across = Math.hypot(right.x - origin.x, right.y - origin.y) / Math.sqrt(leftPitch * rightPitch);
  const down = Math.hypot(bottom.x - origin.x, bottom.y - origin.y) / Math.sqrt(topPitch * bottomPitch);
  // Finder centers span 10 + 4 * version modules. Pixel rounding in a small
  // finder can shift the estimate by several versions on a dense symbol.
  const estimate = Math.min(40, Math.max(1, Math.round(((across + down) / 2 - 10) / 4)));
  const g = Math.sqrt(leftPitch / rightPitch) - 1;
  const h = Math.sqrt(topPitch / bottomPitch) - 1;
  for (const delta of [0, -1, 1, -2, 2, -3, 3]) {
    const version = estimate + delta;
    if (version < 1 || version > 40) continue;
    const size = version * 4 + 17;
    const flat = read(projection(image, triangle, size, 0, 0), size);
    if (flat) return flat;
    const projected = projection(image, triangle, size, g, h);
    const result = read(projected, size);
    if (result) return result;
    if (version === 1 || !projected || !hasFinders(projected, size)) continue;
    const target = alignment(projected, size);
    const refined = target && aligned(image, triangle, size, target);
    const corrected = refined && read(refined, size);
    if (corrected) return corrected;
  }
  return null;
}
