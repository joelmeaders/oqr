/** Positive integer dimensions in pixels, with one grayscale byte or four RGBA bytes per pixel. */
export interface QrImage {
  readonly width: number;
  readonly height: number;
  /** Row-major grayscale or RGBA pixels. An ImageData object works directly. */
  readonly data: Uint8ClampedArray | Uint8Array;
}

export interface BinaryImage {
  width: number;
  height: number;
  pixels: Uint8Array;
}

function grayscale({ width, height, data }: QrImage): Uint8Array | Uint8ClampedArray {
  const length = width * height;
  if (data.length === length) return data;
  if (data.length !== length * 4) throw new RangeError("Expected grayscale or RGBA pixels");
  const gray = new Uint8Array(length);
  for (let i = 0, j = 0; i < length; i++, j += 4) {
    const intensity = (data[j] + 2 * data[j + 1] + data[j + 2]) >> 2;
    const alpha = data[j + 3];
    gray[i] = alpha === 255 ? intensity : 255 - (255 - intensity) * alpha / 255;
  }
  return gray;
}

// Local contrast follows uneven lighting. Flat regions use the frame midpoint so
// large solid modules don't disappear when a whole neighborhood has one color.
export function binarize(image: QrImage): BinaryImage | null {
  const { width, height } = image;
  if (!Number.isSafeInteger(width) || !Number.isSafeInteger(height) || width < 1 || height < 1) {
    throw new RangeError("Invalid image dimensions");
  }
  const gray = grayscale(image);
  if (width < 21 || height < 21) return null;
  const columns = Math.ceil(width / 8);
  const rows = Math.ceil(height / 8);
  const low = new Uint8Array(columns * rows).fill(255);
  const high = new Uint8Array(columns * rows);
  let darkest = 255;
  let lightest = 0;
  for (let y = 0; y < height; y++) {
    const row = (y >> 3) * columns;
    for (let x = 0; x < width; x++) {
      const i = row + (x >> 3);
      const value = gray[y * width + x];
      if (value < low[i]) low[i] = value;
      if (value > high[i]) high[i] = value;
      if (value < darkest) darkest = value;
      if (value > lightest) lightest = value;
    }
  }
  if (lightest - darkest < 8) return null;

  const pixels = new Uint8Array(width * height);
  for (let row = 0; row < rows; row++) {
    for (let col = 0; col < columns; col++) {
      let min = 255;
      let max = 0;
      for (let y = Math.max(0, row - 2); y <= Math.min(rows - 1, row + 2); y++) {
        for (let x = Math.max(0, col - 2); x <= Math.min(columns - 1, col + 2); x++) {
          min = Math.min(min, low[y * columns + x]);
          max = Math.max(max, high[y * columns + x]);
        }
      }
      const threshold = max - min < (lightest - darkest) / 4 ? (darkest + lightest) / 2 : (min + max) / 2;
      const end = Math.min(width, col * 8 + 8);
      for (let y = row * 8; y < Math.min(height, row * 8 + 8); y++) {
        for (let x = col * 8; x < end; x++) {
          const index = y * width + x;
          pixels[index] = gray[index] < threshold ? 1 : 0;
        }
      }
    }
  }
  return { width, height, pixels };
}
