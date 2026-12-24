import assert from "node:assert/strict";
import { test } from "node:test";
import { chromium, firefox, webkit } from "playwright";
import QRCode from "qrcode";

const ticket = await QRCode.toDataURL("TEST0006", { errorCorrectionLevel: "H", width: 600, margin: 3 });

for (const engine of [chromium, firefox, webkit]) {
  test(engine.name(), { timeout: 30000 }, async t => {
    const browser = await engine.launch();
    t.after(() => browser.close());
    const page = await browser.newPage();
    page.setDefaultTimeout(6000);
    // Intercept the whole origin so no HTTP server or external network is needed.
    await page.route("**/*", route => {
      const path = new URL(route.request().url()).pathname;
      if (path === "/") return route.fulfill({ contentType: "text/html", body: "<video muted></video>" });
      if (!/^\/[a-z-]+\.js$/.test(path)) return route.abort();
      return route.fulfill({ path: "dist" + path, contentType: "text/javascript" });
    });
    await page.goto("http://localhost/");
    await page.evaluate(async url => {
      window.qr = await import("/index.js");
      window.video = document.querySelector("video");
      window.image = new Image();
      image.src = url;
      await image.decode();
      window.canvas = document.createElement("canvas");
      canvas.width = 1280;
      canvas.height = 720;
      window.draw = () => {
        const ctx = canvas.getContext("2d");
        ctx.fillStyle = "white";
        ctx.fillRect(0, 0, 1280, 720);
        ctx.drawImage(image, 340, 60);
      };
      draw();
    }, ticket);

    await t.test("reads native ImageData using the shipped ES modules", async () => {
      const texts = await page.evaluate(async () => {
        const image = canvas.getContext("2d").getImageData(0, 0, 1280, 720);
        const bundle = await import("/oqr.js");
        return [qr.decode(image)?.text, bundle.decode(image)?.text];
      });
      assert.deepEqual(texts, ["TEST0006", "TEST0006"]);
    });

    await t.test("reports unsupported camera environments before requesting permission", async () => {
      const result = await page.evaluate(async () => {
        Object.defineProperty(navigator, "mediaDevices", { configurable: true, value: undefined });
        const scanner = new qr.QrScanner(video, { onScan() {} });
        return scanner.start().catch(error => error.name);
      });
      assert.equal(result, "NotSupportedError");
    });

    const supportsVideo = await page.evaluate(() => !!canvas.captureStream && !!video.requestVideoFrameCallback);
    if (!supportsVideo) {
      await t.test("camera stream", { skip: "Engine lacks canvas video capture or frame callbacks" }, () => {});
      return;
    }

    await t.test("releases a late permission grant and propagates denial", async () => {
      const result = await page.evaluate(async () => {
        const scanner = new qr.QrScanner(video, { onScan() {} });
        const stream = canvas.captureStream();
        let grant;
        const media = { getUserMedia: () => new Promise(resolve => { grant = resolve; }) };
        Object.defineProperty(navigator, "mediaDevices", { configurable: true, value: media });
        const pending = scanner.start();
        scanner.stop();
        grant(stream);
        await pending;
        media.getUserMedia = async () => { throw new DOMException("Denied", "NotAllowedError"); };
        const denied = await scanner.start().catch(error => error.name);
        return [stream.getTracks()[0].readyState, video.srcObject === null, denied];
      });
      assert.deepEqual(result, ["ended", true, "NotAllowedError"]);
    });

    await t.test("ignores a superseded playback failure and stops only the owned preview", async () => {
      const result = await page.evaluate(async () => {
        const [first, second, foreign] = Array.from({ length: 3 }, () => canvas.captureStream());
        const firstPlay = Promise.withResolvers();
        const secondPlay = Promise.withResolvers();
        const lateFailure = Promise.withResolvers();
        const ownPlay = Object.getOwnPropertyDescriptor(video, "play");
        const scanner = new qr.QrScanner(video, { onScan() {} });
        const states = [];
        try {
          const streams = [first, second];
          navigator.mediaDevices.getUserMedia = async () => streams.shift();
          let playback = firstPlay;
          video.play = () => {
            playback.resolve(video.srcObject);
            return playback === firstPlay ? lateFailure.promise : Promise.resolve();
          };
          const oldStart = scanner.start();
          if (await firstPlay.promise !== first) throw Error("Wrong first preview");
          playback = secondPlay;
          const currentStart = scanner.start();
          if (await secondPlay.promise !== second) throw Error("Wrong second preview");
          await currentStart;
          lateFailure.reject(new Error("Superseded playback"));
          await oldStart;
          states.push(first.getTracks()[0].readyState, video.srcObject === second);

          video.srcObject = foreign;
          scanner.stop();
          states.push(second.getTracks()[0].readyState, foreign.getTracks()[0].readyState,
            video.srcObject === foreign);
          return states;
        } finally {
          scanner.stop();
          foreign.getTracks().forEach(track => track.stop());
          video.srcObject = null;
          if (ownPlay) Object.defineProperty(video, "play", ownPlay);
          else delete video.play;
        }
      });
      assert.deepEqual(result, ["ended", true, "ended", "live", true]);
    });

    await t.test("switches cameras, delivers source coordinates, pauses and releases tracks", async () => {
      const devices = await page.evaluate(async () => {
        window.results = [];
        window.streams = [];
        window.constraints = [];
        navigator.mediaDevices.enumerateDevices = async () => [
          { deviceId: "mic", kind: "audioinput" }, { deviceId: "rear", kind: "videoinput" },
        ];
        navigator.mediaDevices.getUserMedia = async options => {
          constraints.push(options);
          const stream = canvas.captureStream(24);
          streams.push(stream);
          return stream;
        };
        window.scanner = new qr.QrScanner(video, { onScan: result => results.push(result) });
        window.timer = setInterval(draw, 40);
        await scanner.start();
        return qr.QrScanner.listCameras();
      });
      assert.deepEqual(devices.map(device => device.deviceId), ["rear"]);
      await page.waitForFunction(() => results.length > 0);
      const scan = await page.evaluate(async () => {
        // Keep presenting the same code through several scan intervals.
        for (let i = 0; i < 8; i++) await new Promise(resolve => video.requestVideoFrameCallback(resolve));
        scanner.pause();
        return [results[0].text, results[0].corners[0].x, results[0].corners[0].y];
      });
      assert.equal(scan[0], "TEST0006");
      assert.ok(Math.abs(scan[1] - 407) < 4 && Math.abs(scan[2] - 127) < 4);
      await page.evaluate(async url => {
        image.src = url;
        await image.decode();
        draw();
        await new Promise(resolve => video.requestVideoFrameCallback(() => video.requestVideoFrameCallback(resolve)));
      }, await QRCode.toDataURL("SECOND", { width: 600 }));
      assert.equal(await page.evaluate(() => results.length), 1);
      await page.evaluate(() => scanner.resume());
      await page.waitForFunction(() => results.some(result => result.text === "SECOND"));
      const state = await page.evaluate(async () => {
        await scanner.start({ deviceId: "rear" });
        const first = streams[0].getTracks()[0].readyState;
        scanner.stop();
        scanner.stop();
        clearInterval(timer);
        return [first, streams[1].getTracks()[0].readyState, video.srcObject === null,
          constraints[1].video.deviceId, constraints[1].audio];
      });
      assert.deepEqual(state, ["ended", "ended", true, { exact: "rear" }, false]);
    });

    await t.test("reports a capture failure after releasing the camera and stops scanning", async () => {
      const state = await page.evaluate(async () => {
        const stream = canvas.captureStream(24);
        const track = stream.getVideoTracks()[0];
        navigator.mediaDevices.getUserMedia = async () => stream;
        const originalDraw = CanvasRenderingContext2D.prototype.drawImage;
        const failure = Promise.withResolvers();
        let failures = 0;
        const scanner = new qr.QrScanner(video, {
          onScan() {},
          onError(error) {
            failures++;
            failure.resolve([error.name, track.readyState, video.srcObject === null]);
          },
        });
        CanvasRenderingContext2D.prototype.drawImage = function (source, ...args) {
          if (source === video) throw new DOMException("Cannot capture this frame", "InvalidStateError");
          return originalDraw.call(this, source, ...args);
        };
        const timer = setInterval(draw, 40);
        let deadline;
        try {
          await scanner.start();
          const outcome = await Promise.race([
            failure.promise,
            new Promise((_, reject) => { deadline = setTimeout(() => reject(Error("No capture failure")), 4000); }),
          ]);
          scanner.resume();
          return [...outcome, failures, video.srcObject === null];
        } finally {
          clearTimeout(deadline);
          clearInterval(timer);
          scanner.stop();
          CanvasRenderingContext2D.prototype.drawImage = originalDraw;
        }
      });
      assert.deepEqual(state, ["InvalidStateError", "ended", true, 1, true]);
    });
  });
}
