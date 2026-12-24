import { countBits, eciTailBytes, kanjiCode } from "./segments.js";

const alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ $%*+-./:";
const encoding: Record<number, string> = {
  20: "shift_jis", 21: "windows-1250", 22: "windows-1251", 23: "windows-1252",
  24: "windows-1256", 25: "utf-16be", 26: "utf-8", 28: "big5", 29: "gb18030", 30: "euc-kr",
};

// Unlabelled web QR symbols commonly use UTF-8. Preserve every byte if that fails.
function byteText(bytes: Uint8Array, eci: number | undefined): string {
  if (eci === 1 || eci === 3) return String.fromCharCode(...bytes);
  if (eci === 27 && !bytes.some(byte => byte > 127)) return String.fromCharCode(...bytes);
  const label = eci === undefined ? "utf-8" : encoding[eci];
  if (!label) throw new RangeError("Unsupported ECI");
  try {
    return new TextDecoder(label, { fatal: true }).decode(bytes);
  } catch (error) {
    if (eci !== undefined) throw error;
    return String.fromCharCode(...bytes);
  }
}

export function parsePayload(data: Uint8Array, version: number): { text: string; bytes: Uint8Array } | null {
  let cursor = 0;
  function read(width: number): number {
    if (cursor + width > data.length * 8) throw new RangeError("Truncated segment");
    let value = 0;
    for (let i = 0; i < width; i++, cursor++) {
      value = value * 2 + ((data[cursor >> 3] >> (7 - (cursor & 7))) & 1);
    }
    return value;
  }

  const bytes: number[] = [];
  let text = "";
  let eci: number | undefined;
  try {
    while (cursor + 4 <= data.length * 8) {
      const mode = read(4);
      if (mode === 0) break;
      if (mode === 7) {
        const first = read(8);
        const tail = eciTailBytes(first);
        if (tail === 0) eci = first;
        else if (tail === 1) eci = (first - 128) * 256 + read(8);
        else if (tail === 2) eci = (first - 192) * 65536 + read(16);
        else return null;
        continue;
      }

      if (mode !== 1 && mode !== 2 && mode !== 4 && mode !== 8) return null;
      let count = read(countBits(mode, version));
      if (mode === 1 || mode === 2) {
        let segment = "";
        while (count > 0) {
          if (mode === 1) {
            const digits = Math.min(count, 3);
            const value = read(3 * digits + 1);
            if (value >= 10 ** digits) return null;
            segment += String(value).padStart(digits, "0");
            count -= digits;
          } else {
            const pair = count >= 2;
            const value = read(pair ? 11 : 6);
            if (value >= (pair ? 45 * 45 : 45)) return null;
            if (pair) segment += alphabet[Math.floor(value / 45)];
            segment += alphabet[value % 45];
            count -= pair ? 2 : 1;
          }
        }
        text += segment;
        for (const char of segment) bytes.push(char.charCodeAt(0));
      } else {
        const start = bytes.length;
        if (mode === 4) {
          for (let i = 0; i < count; i++) bytes.push(read(8));
        } else {
          for (let i = 0; i < count; i++) {
            const jis = kanjiCode(read(13));
            bytes.push(jis >> 8, jis & 255);
          }
        }
        text += byteText(Uint8Array.from(bytes.slice(start)), mode === 8 ? 20 : eci);
      }
    }
  } catch (error) {
    if (error instanceof RangeError || error instanceof TypeError) return null;
    throw error;
  }
  return bytes.length ? { text, bytes: Uint8Array.from(bytes) } : null;
}
