import assert from "node:assert/strict";
import { run } from "node:test";

const replay = run({ files: ["replay.mjs"], coverage: true, coverageIncludeGlobs: "**/dist/scanner.js" });
for await (const { type, data } of replay) {
  if (type === "test:fail") throw data.details.error;
  if (type === "test:coverage") {
    assert.equal(data.summary.files.length, 1);
    console.log(data.summary.totals.coveredLinePercent);
  }
}
