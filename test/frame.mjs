import QRCode from "qrcode";

// Render from the encoder's public module matrix using inverse camera rays.
// Coordinates range from -1 to 1 across the symbol (quiet zone excluded).
export function frame(text, {
  version, level = "H", mask, pitch = 6, margin = 4,
  angle = 0, tiltX = 0, tiltY = 0, inverted = false, gradient = 0, noise = 0,
  width, height, cx, cy, rgba = false,
} = {}) {
  const { modules } = QRCode.create(text, { version, maskPattern: mask, errorCorrectionLevel: level });
  const size = modules.size;
  width ??= Math.ceil((size + 2 * margin) * pitch);
  height ??= width;
  cx ??= width / 2;
  cy ??= height / 2;
  const data = new Uint8ClampedArray(width * height * (rgba ? 4 : 1));
  const cosine = Math.cos(angle) / pitch;
  const sine = Math.sin(angle) / pitch;
  let seed = 405;
  for (let y = 0; y < height; y++) {
    for (let x = 0; x < width; x++) {
      const dx = x + 0.5 - cx;
      const dy = y + 0.5 - cy;
      const u = dx * cosine + dy * sine;
      const v = dy * cosine - dx * sine;
      const depth = 1 + 2 * (tiltX * u + tiltY * v) / size;
      const col = Math.floor(size / 2 + u / depth);
      const row = Math.floor(size / 2 + v / depth);
      const dark = col >= 0 && row >= 0 && col < size && row < size && !!modules.get(row, col);
      seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
      const value = (dark !== inverted ? 10 : 245 - gradient) + gradient * x / width +
        noise * (seed / 2 ** 32 - 0.5);
      if (rgba) {
        const pos = (y * width + x) * 4;
        data[pos] = data[pos + 1] = data[pos + 2] = value;
        data[pos + 3] = 255;
      } else {
        data[y * width + x] = value;
      }
    }
  }
  return { width, height, data };
}
