import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import ReedSolomonEncoder from "qrcode/lib/core/reed-solomon-encoder.js";
import { repair } from "../dist/reed-solomon.js";

const [lake, lean] = process.argv.slice(2);
const rows = [];
let seed = 4127;
const pick = n => {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return Math.floor(seed / 2 ** 32 * n);
};
for (const parity of [7, 10, 13, 15, 16, 17, 18, 20, 22, 24, 26, 28, 30]) {
  for (const length of [parity + 1, parity + 29, 255]) {
    const data = Uint8Array.from({ length: length - parity }, () => pick(256));
    const block = [...data, ...new ReedSolomonEncoder(parity).encode(data)];
    for (const count of [0, 1, Math.floor(parity / 2), Math.floor(parity / 2) + 1]) {
      const received = block.slice();
      const positions = new Set();
      while (positions.size < count) positions.add(pick(length));
      for (const i of positions) received[i] ^= 1 + pick(255);
      rows.push([parity, received]);
    }
  }
}

const outcomes = JSON.parse(execFileSync(lake,
  ["env", lean, "--run", "test/generate-qr-repair.lean", "--replay"],
  { encoding: "utf8", input: JSON.stringify(rows) }));
assert.equal(outcomes.length, rows.length);
for (const [i, [parity, received]] of rows.entries()) {
  const block = Uint8Array.from(received);
  assert.notEqual(outcomes[i], null, `Lean modeled an oversized copy for block ${i}`);
  const [accepted, bytes] = outcomes[i];
  assert.equal(repair(block, parity), accepted, `repair result for block ${i}`);
  assert.deepEqual([...block], bytes, `repair bytes for block ${i}`);
}
console.log(`The shipped repair matched the Lean target evaluator on ${rows.length} blocks.`);
