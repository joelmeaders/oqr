import { binarize, type QrImage } from "./binary.js";
import { triangles } from "./find.js";
import { sample, type QrResult } from "./sample.js";

export { decodeGrid, type QrPayload } from "./grid.js";
export type { ErrorCorrection } from "./blocks.js";
export type { QrImage } from "./binary.js";
export type { Point } from "./find.js";
export type { QrResult } from "./sample.js";

/**
 * Read the first decodable QR symbol without changing the input pixels.
 * @returns A payload with source-image corners, or null if no symbol was read.
 * @throws RangeError for invalid dimensions or an inconsistent pixel buffer length.
 */
export function decode(image: QrImage): QrResult | null {
  const binary = binarize(image);
  if (!binary) return null;
  for (const triangle of triangles(binary)) {
    const result = sample(binary, triangle);
    if (result) return result;
  }
  return null;
}
