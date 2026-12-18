import { binarize, type QrImage } from "./binary.js";
import { triangles } from "./find.js";
import { sample, type QrResult } from "./sample.js";

export { decodeGrid, type QrPayload } from "./grid.js";
export type { ErrorCorrection } from "./blocks.js";
export type { QrImage } from "./binary.js";
export type { Point } from "./find.js";
export type { QrResult } from "./sample.js";

/** Decode the first readable QR symbol in a grayscale or RGBA frame. */
export function decode(image: QrImage): QrResult | null {
  const binary = binarize(image);
  if (!binary) return null;
  for (const triangle of triangles(binary)) {
    const result = sample(binary, triangle);
    if (result) return result;
  }
  return null;
}
