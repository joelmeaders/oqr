import assert from "node:assert/strict";
import { test } from "node:test";
import { decode } from "oqr-scanner";
import { frame } from "./frame.mjs";

test("reads high-correction tickets at fractional module sizes", () => {
  for (const [text, width] of [["TEST0006", 600], ["TEST0029", 320], ["TEST0113", 480]]) {
    const result = decode(frame(text, { pitch: width / 27, width, margin: 3, rgba: true }));
    assert.equal(result?.text, text);
    assert.equal(result.version, 1);
    assert.equal(result.errorCorrection, "H");
    const near = width / 9;
    const far = width - near;
    const expected = [[near, near], [far, near], [far, far], [near, far]];
    result.corners.forEach(({ x, y }, i) => {
      assert.ok(Math.hypot(x - expected[i][0], y - expected[i][1]) < 2);
    });
  }
});

test("detects all 40 versions with rotation, perspective and uneven lighting", () => {
  for (let version = 1; version <= 40; version++) {
    const text = "READ" + version;
    const image = frame(text, {
      version, pitch: 4, margin: 70, angle: version * 0.37,
      tiltX: 0.09, tiltY: -0.06, inverted: version % 2 === 0,
      gradient: 110, noise: 35, level: "LMQH"[version % 4],
    });
    const result = decode(image);
    assert.equal(result?.text, text, "version " + version);
    assert.equal(result.version, version);
  }
});

test("reads a small off-center symbol in an RGBA frame", () => {
  const input = frame("OFF CENTER", {
    width: 640, height: 480, cx: 530, cy: 90, angle: -0.83, pitch: 4, rgba: true,
  });
  const before = input.data.slice();
  assert.equal(decode(input)?.text, "OFF CENTER");
  assert.deepEqual(input.data, before);
});

test("rejects empty, cropped and transparent images and flags invalid dimensions", () => {
  assert.equal(decode({ width: 640, height: 480, data: new Uint8Array(640 * 480) }), null);
  assert.equal(decode(frame("MISSING", { cx: 0 })), null);
  const transparent = frame("HIDDEN", { rgba: true });
  for (let i = 3; i < transparent.data.length; i += 4) transparent.data[i] = 0;
  assert.equal(decode(transparent), null);
  assert.throws(() => decode({ ...transparent, width: 1 }), RangeError);
});

test("resolves dense low-correction symbols where diagonal sampling rounds the module pitch", () => {
  for (const [version, pitch] of [[27, 1.5], [40, 2.5]]) {
    const input = frame("LOWTEST", { version, pitch, margin: version + 8, angle: Math.PI / 4, level: "L" });
    assert.equal(decode(input)?.text, "LOWTEST");
  }
});

test("reads blurred alignment marks on small tilted symbols", () => {
  for (const [text, options] of [
    ["TEST1118", { version: 7, pitch: 3.19093, angle: 1.3391, tiltX: 0.145, tiltY: -0.157,
      gradient: 22.31, noise: 29.64, margin: 23, mask: 6 }],
    ["TEST1276", { version: 5, pitch: 3.31215, angle: 0.28429, tiltX: -0.0624, tiltY: -0.0565,
      gradient: 78.47, noise: 21.36, margin: 19, mask: 4, level: "L" }],
  ]) {
    const input = frame(text, options);
    const { data, width, height } = input;
    const source = data.slice();
    for (let y = 1; y < height - 1; y++) {
      for (let x = 1; x < width - 1; x++) {
        let sum = 0;
        for (let row = y - 1; row <= y + 1; row++) {
          const i = row * width + x;
          sum += source[i - 1] + source[i] + source[i + 1];
        }
        data[y * width + x] = sum / 9;
      }
    }
    assert.equal(decode(input)?.text, text);
  }
});
