import { decode, QrScanner, type QrResult } from "../src/index.js";

const video = document.querySelector("video")!;
const canvas = document.querySelector("canvas")!;
const button = document.querySelector("button")!;
const file = document.querySelector("input")!;
const placeholder = document.querySelector("span")!;
const status = document.querySelector("#status")!;
const output = document.querySelector("output")!;
const scanner = new QrScanner(video, { onScan: show, onError: report });
let selection = 0;

function show(result: QrResult | null): void {
  status.textContent = result
    ? "Version " + result.version + " · Correction " + result.errorCorrection + " · " + result.bytes.length + " bytes"
    : "No QR symbol found. Try a clearer image.";
  output.value = result?.text ?? "";
}

function stop(): void {
  selection++;
  scanner.stop();
  button.textContent = "Start camera";
  video.hidden = canvas.hidden = true;
  placeholder.hidden = false;
  status.textContent = "Camera off";
}

function report(error: unknown): void {
  stop();
  status.textContent = error instanceof Error ? error.message : "Unable to scan.";
}

button.onclick = async () => {
  if (!video.hidden) return stop();
  selection++;
  placeholder.hidden = canvas.hidden = true;
  video.hidden = false;
  button.textContent = "Stop camera";
  output.value = "";
  status.textContent = "Hold a QR symbol in view.";
  try {
    await scanner.start();
  } catch (error) {
    report(error);
  }
};

file.onchange = async () => {
  const image = file.files?.[0];
  if (!image) return;
  file.value = "";
  stop();
  const current = selection;
  output.value = "";
  status.textContent = "Reading image…";
  try {
    const bitmap = await createImageBitmap(image);
    try {
      if (current !== selection) return;
      const scale = Math.min(1, 2048 / Math.max(bitmap.width, bitmap.height));
      canvas.width = Math.max(1, Math.round(bitmap.width * scale));
      canvas.height = Math.max(1, Math.round(bitmap.height * scale));
      const context = canvas.getContext("2d")!;
      context.drawImage(bitmap, 0, 0, canvas.width, canvas.height);
      placeholder.hidden = true;
      canvas.hidden = false;
      show(decode(context.getImageData(0, 0, canvas.width, canvas.height)));
    } finally {
      bitmap.close();
    }
  } catch (error) {
    if (current === selection) report(error);
  }
};

window.addEventListener("pagehide", stop);
