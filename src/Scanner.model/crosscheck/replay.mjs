import assert from "node:assert/strict";
import { execSync } from "node:child_process";
import { copyFileSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { QrScanner } from "oqr-scanner";

const stories = [
  ["TakeOver", "Stop", "Start", "Deny 1", "Stop"],
  ["Start", "Stop", "Grant 1"],
  ["Start", "Start", "Grant 2", "Played 2", "Grant 1", "Stop"],
  ["Start", "Grant 1", "Start", "Grant 2", "PlayFailed 1", "Played 2", "Ended 2"],
  ["Start", "Grant 1", "TakeOver", "Stop", "Played 1"],
  ["Start", "Pause", "Grant 1", "Played 1", "Resume", "Resume", "Frame", "CaptureFailed"],
  ["Start", "Grant 1", "Ended 1", "PlayFailed 1"],
  ["Start", "Grant 1", "PlayFailed 1", "Start", "Deny 2", "Unsupported"],
  ["Start", "Grant 1", "Resume", "Played 1", "Detach", "Pause", "Resume", "Stop"],
];

const cases = Number(process.env.PDD_CASES ?? 100);
assert.ok(Number.isSafeInteger(cases) && cases >= 0);
let seed = 1;
for (const char of process.env.PDD_SEED ?? "oqr") seed = (Math.imul(seed, 31) + char.charCodeAt(0)) >>> 0;
function pick(events) {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return events[Math.floor(seed / 2 ** 32 * events.length)];
}

const tuple = items => `<<${items.join(",")}>>`;
const set = items => `{${[...items].join(",")}}`;

// Drive the published class through its browser interfaces. Observe only promises,
// callbacks, tracks and the preview, leaving session identity and pause state private.
async function record(story) {
  const phases = Array(4).fill("unused");
  const cameras = new Map();
  const playback = new Map();
  const frames = new Map();
  const live = new Map();
  const released = new Set();
  const errors = new Set();
  let started = 0;
  let nextFrame = 0;
  let actor = 0;
  let captureError = false;
  const context = {
    canvas: {},
    drawImage() { if (captureError) throw new Error("Capture failed"); },
    getImageData: () => ({ width: 1, height: 1, data: Uint8Array.of(0) }),
  };
  const video = {
    ownerDocument: { createElement: () => ({ getContext: () => context }) },
    videoWidth: 1, videoHeight: 1, srcObject: null,
    play() {
      const id = this.srcObject.id;
      phases[id - 1] = "play";
      const pending = Promise.withResolvers();
      playback.set(id, pending);
      return pending.promise;
    },
    cancelVideoFrameCallback: id => frames.delete(id),
  };
  navigator.mediaDevices = {
    getUserMedia() {
      const pending = Promise.withResolvers();
      cameras.set(started, pending);
      return pending.promise;
    },
  };
  const scanner = new QrScanner(video, {
    onScan: () => assert.fail("A blank frame cannot produce a scan"),
    onError() {
      assert.ok(!errors.has(actor), "A session must report a runtime failure only once");
      errors.add(actor);
    },
  });

  const trace = [];
  for (let step = 0; step < (story?.length ?? 20); step++) {
    const events = ["Stop", "Pause", "Resume", "TakeOver", "Detach"];
    if (started < phases.length) events.push("Start", "Start", "Unsupported");
    for (const id of cameras.keys()) events.push(`Grant ${id}`, `Deny ${id}`);
    for (const id of playback.keys()) events.push(`Played ${id}`, `PlayFailed ${id}`);
    for (const id of live.keys()) events.push(`Ended ${id}`);
    if (frames.size) events.push("Frame", "CaptureFailed");
    const [name, id] = (story?.[step] ?? pick(events)).split(" ");
    actor = Number(id ?? 0);
    if (name === "Start" || name === "Unsupported") {
      const index = started++;
      actor = started;
      video.requestVideoFrameCallback = name === "Unsupported" ? undefined : callback => {
        frames.set(++nextFrame, callback);
        return nextFrame;
      };
      phases[index] = "camera";
      scanner.start().then(() => phases[index] = "resolved", () => phases[index] = "rejected");
    } else if (name === "Grant") {
      const track = new EventTarget();
      const owner = actor;
      track.stop = () => { live.delete(owner); released.add(owner); };
      live.set(owner, track);
      cameras.get(owner).resolve({ id: owner, getTracks: () => [track], getVideoTracks: () => [track] });
      cameras.delete(owner);
    } else if (name === "Deny") {
      cameras.get(actor).reject(new Error("Denied"));
      cameras.delete(actor);
    } else if (name === "Played" || name === "PlayFailed") {
      if (name === "Played") playback.get(actor).resolve();
      else playback.get(actor).reject(new Error("Playback failed"));
      playback.delete(actor);
    } else if (name === "Ended") {
      live.get(actor).dispatchEvent(new Event("ended"));
    } else if (name === "Frame" || name === "CaptureFailed") {
      actor = live.keys().next().value;
      const [handle, callback] = frames.entries().next().value;
      frames.delete(handle);
      captureError = name === "CaptureFailed";
      callback((step + 1) * 1000);
    } else if (name === "TakeOver") video.srcObject = { id: -1 };
    else if (name === "Detach") video.srcObject = null;
    else scanner[name.toLowerCase()]();

    await new Promise(resolve => setImmediate(resolve));
    const observed = tuple([tuple(phases.map(p => JSON.stringify(p))), video.srcObject?.id ?? 0,
      frames.size, set(live.keys()), set(released), set(errors)]);
    trace.push(tuple([JSON.stringify(name), actor, observed]));
  }
  return trace;
}

const traces = [];
for (const story of stories) traces.push(await record(story));
for (let i = 0; i < cases; i++) traces.push(await record());
const dir = mkdtempSync(join(tmpdir(), "oqr-replay-"));
try {
  for (const file of ["../Scanner.tla", "Replay.tla", "Replay.cfg"]) {
    copyFileSync(new URL(file, import.meta.url), join(dir, file.split("/").at(-1)));
  }
  writeFileSync(join(dir, "Traces.tla"), `---- MODULE Traces ----
EXTENDS Integers
Traces == <<${traces.map(tuple).join(",\n")}>>
====\n`);
  const result = execSync("pdd-kit tool tla tlc Replay.tla --config Replay.cfg", { cwd: dir, encoding: "utf8" });
  // Every trace has a distinct initial state and one new (run, step) per event.
  const states = traces.reduce((n, trace) => n + 1 + trace.length, 0);
  assert.match(result, new RegExp(`^PASS: TLC explored all ${states} distinct reachable states`, "m"));
  console.log(JSON.stringify({ cases, edge_cases: stories.length, disagreements: 0, replayed: traces.length, examples: [] }));
} catch (error) {
  if (!error.status) throw error;
  // Preserve TLC's distinction between a counterexample and an unreadable model.
  console.error(error.stdout);
  process.exitCode = error.status;
} finally {
  rmSync(dir, { recursive: true, force: true });
}
