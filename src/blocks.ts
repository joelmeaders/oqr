import { repair } from "./reed-solomon.js";

export type ErrorCorrection = "L" | "M" | "Q" | "H";

// Model 2 block layout, indexed by version minus one. The longer blocks come last.
const parityPerBlock = {
  L: [7,10,15,20,26,18,20,24,30,18,20,24,26,30,22,24,28,30,28,28,28,28,30,30,26,28,30,30,30,30,30,30,30,30,30,30,30,30,30,30],
  M: [10,16,26,18,24,16,18,22,22,26,30,22,22,24,24,28,28,26,26,26,26,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28],
  Q: [13,22,18,26,18,24,18,22,20,24,28,26,24,20,30,24,28,28,26,30,28,30,30,30,30,28,30,30,30,30,30,30,30,30,30,30,30,30,30,30],
  H: [17,28,22,16,22,28,26,26,24,28,24,28,22,24,24,30,28,28,26,28,30,24,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30],
};

const blockCount = {
  L: [1,1,1,1,1,2,2,2,2,4,4,4,4,4,6,6,6,6,7,8,8,9,9,10,12,12,12,13,14,15,16,17,18,19,19,20,21,22,24,25],
  M: [1,1,1,2,2,4,4,4,5,5,5,8,9,9,10,10,11,13,14,16,17,17,18,20,21,23,25,26,28,29,31,33,35,37,38,40,43,45,47,49],
  Q: [1,1,2,2,4,4,6,6,8,8,8,10,12,16,12,17,16,18,21,20,23,23,25,27,29,34,34,35,38,40,43,45,48,51,53,56,59,62,65,68],
  H: [1,1,2,4,4,4,5,6,8,8,11,11,16,16,18,16,19,21,25,25,25,34,30,32,35,37,40,42,45,48,51,54,57,60,63,66,70,74,77,81],
};

export function recoverData(words: Uint8Array, version: number, level: ErrorCorrection): Uint8Array | null {
  const count = blockCount[level][version - 1];
  const parity = parityPerBlock[level][version - 1];
  const data = new Uint8Array(words.length - count * parity);
  const common = Math.floor(data.length / count);
  const shortCount = count - data.length % count;
  let offset = 0;
  for (let b = 0; b < count; b++) {
    const length = b < shortCount ? common : common + 1;
    const block = new Uint8Array(length + parity);
    for (let i = 0; i < common; i++) block[i] = words[i * count + b];
    if (length > common) block[common] = words[common * count + b - shortCount];
    for (let i = 0; i < parity; i++) block[length + i] = words[data.length + i * count + b];
    if (!repair(block, parity)) return null;
    data.set(block.subarray(0, length), offset);
    offset += length;
  }
  return data;
}
