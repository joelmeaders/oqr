# oQR

**A complete browser QR scanner in under 8 KiB gzipped.** [oqr-scanner](https://www.npmjs.com/package/oqr-scanner) reads QR codes from a live camera or a still image. Decoding happens on the device, so scans work offline once your app loads. No image uploads, API keys, or runtime dependencies.

| What you need | Import from | Minified | Minified + gzip |
| --- | --- | ---: | ---: |
| Camera scanning and image decoding | `oqr-scanner` | 18.6 KiB | **7.9 KiB** |
| Image decoding only | `oqr-scanner/decode` | 15.7 KiB | **6.7 KiB** |

Both builds include TypeScript declarations and support standard QR versions 1–40 at all four error correction levels. [See how we measure bundle size](test/size.mjs).

## Install

```sh
npm install oqr-scanner
```

## Scan with a camera

Use HTTPS or localhost and a browser with `requestVideoFrameCallback`. Connect the scanner to a `<video muted playsinline></video>` element.

```js
import { QrScanner } from "oqr-scanner";

const scanner = new QrScanner(document.querySelector("video"), {
  onScan(result) {
    console.log(result.text);
    scanner.stop(); // Release the camera after the first scan.
  },
  onError: console.error,
});

await scanner.start(); // Rejects if permission is denied.
```

For continuous scanning, remove `scanner.stop()` from the callback and call it when leaving the page. The scanner suppresses duplicate reads while the same text stays in view and reports new text immediately.

- Set `maxScansPerSecond` to limit how often the scanner checks a frame. The default is 12 attempts per second.
- Use `pause()` and `resume()` to keep the preview active while you handle a result.
- To switch cameras, choose a device from `await QrScanner.listCameras()` and call `await scanner.start({ deviceId })`.

## Decode an image

```js
import { decode } from "oqr-scanner/decode";

const canvas = document.querySelector("canvas"); // Contains the image to scan.
const image = canvas.getContext("2d").getImageData(0, 0, canvas.width, canvas.height);
const result = decode(image);
if (result) console.log(result.text, result.corners);
```

`decode()` returns the first readable symbol or `null`. Results include the original payload bytes, QR version, correction level, and four corners in source pixels. For an already sampled grid, use `decodeGrid(modules)` with a square, row-major `Uint8Array` of dark (1) and light (0) modules, excluding the quiet zone.

## Contributing

Run `pnpm install`, then `pnpm demo` to try the camera and image picker or `pnpm test` to run the decoder tests. Use [Conventional Commits](https://www.conventionalcommits.org/en/v1.0.0/) for commits and PR titles, such as `fix(camera): release the stream after cancellation`. PRs squash into `main` using the PR title.

### Formal verification

[PDD Kit](https://github.com/githubnext/pdd-kit) checks selected decoder operations with Lean and explores camera lifecycle races with TLC. See the [contracts and examples](plans/__plan__.md) and [how to run the checks](research/__research__.md). The proofs cover parts of the decoding pipeline. The camera model bounds the number of starts.

[MIT license](https://github.com/joelmeaders/oqr/blob/main/LICENSE)
