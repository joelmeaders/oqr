import { decode, type Point, type QrResult } from "./decode.js";

export interface ScannerOptions {
  /** Reports a changed payload immediately. Repeated text is suppressed until a scan misses it for at least a second. */
  onScan: (result: QrResult) => void;
  /** Runtime capture errors. Permission and startup errors reject start(). */
  onError?: (error: unknown) => void;
  /** Positive scan rate limit. Defaults to 12 attempts per second. */
  maxScansPerSecond?: number;
}

function cameras(): MediaDevices {
  if (!navigator.mediaDevices) {
    throw new DOMException("Camera access requires a supported browser on HTTPS or localhost", "NotSupportedError");
  }
  return navigator.mediaDevices;
}

/** Reads QR symbols from a video preview. Call stop() before removing the video. */
export class QrScanner {
  private readonly interval: number;
  private readonly context: CanvasRenderingContext2D;
  private session?: AbortController;
  private stream?: MediaStream;
  private request?: number;
  private paused = false;
  private nextScan = 0;
  private misses = 0;
  private lastText?: string;
  private lastSeen = 0;

  /** Bind a preview element and callbacks. Camera permission is requested by start(). */
  constructor(private readonly video: HTMLVideoElement, private readonly options: ScannerOptions) {
    const rate = options.maxScansPerSecond ?? 12;
    if (!Number.isFinite(rate) || rate <= 0) throw new RangeError("Expected a positive scan rate");
    this.interval = 1000 / rate;
    const canvas = video.ownerDocument.createElement("canvas");
    const context = canvas.getContext("2d", { willReadFrequently: true });
    if (!context) throw new Error("2D canvas unavailable");
    this.context = context;
  }

  /** List video inputs without requesting permission. Labels may be empty until permission is granted. */
  static async listCameras(): Promise<MediaDeviceInfo[]> {
    const devices = await cameras().enumerateDevices();
    return devices.filter(device => device.kind === "videoinput");
  }

  /**
   * Start the preferred rear camera or switch to an exact device ID.
   * Rejects on permission, camera or playback failure. A later start() or stop()
   * supersedes this request and releases any stream granted after cancellation.
   */
  async start({ deviceId }: { deviceId?: string } = {}): Promise<void> {
    this.stop();
    const session = new AbortController();
    this.session = session;
    const { signal } = session;
    try {
      if (!this.video.requestVideoFrameCallback) {
        throw new DOMException("Video frame callbacks unavailable", "NotSupportedError");
      }
      const stream = await cameras().getUserMedia({
        video: {
          width: { ideal: 1280 },
          ...(deviceId ? { deviceId: { exact: deviceId } } : { facingMode: { ideal: "environment" } }),
        },
        audio: false,
      });
      if (signal.aborted) {
        stream.getTracks().forEach(track => track.stop());
        return;
      }
      this.stream = stream;
      for (const track of stream.getVideoTracks()) {
        track.addEventListener("ended", () => {
          this.fail(new DOMException("Camera disconnected", "NotReadableError"));
        }, { signal });
      }
      this.video.playsInline = true;
      this.video.srcObject = stream;
      await this.video.play();
      if (!signal.aborted) this.schedule();
    } catch (error) {
      if (signal.aborted) return;
      this.stop();
      throw error;
    }
  }

  /** Pause decoding while keeping the camera preview active. */
  pause(): void {
    this.paused = true;
    if (this.request !== undefined) this.video.cancelVideoFrameCallback(this.request);
    this.request = undefined;
    this.lastText = undefined;
  }

  /** Resume a paused preview. A stopped scanner needs start() instead. */
  resume(): void {
    this.paused = false;
    this.nextScan = 0;
    this.schedule();
  }

  /** Release only the stream acquired by this scanner, including late permission grants. */
  stop(): void {
    this.session?.abort();
    this.session = undefined;
    this.pause();
    this.paused = false;
    this.nextScan = 0;
    this.misses = 0;
    if (this.stream) {
      this.stream.getTracks().forEach(track => track.stop());
      if (this.video.srcObject === this.stream) this.video.srcObject = null;
      this.stream = undefined;
    }
    this.context.canvas.width = 0;
  }

  private fail(error: unknown): void {
    this.stop();
    if (this.options.onError) this.options.onError(error);
    else throw error;
  }

  private schedule(): void {
    if (this.stream && !this.paused && this.request === undefined) {
      this.request = this.video.requestVideoFrameCallback(this.frame);
    }
  }

  private readonly frame = (now: number): void => {
    this.request = undefined;
    this.schedule();
    if (now < this.nextScan || this.video.ownerDocument.hidden || !this.video.videoWidth) return;
    this.nextScan = now + this.interval;
    let result: QrResult | null;
    try {
      result = this.capture();
    } catch (error) {
      this.fail(error);
      return;
    }
    if (!result) {
      this.misses++;
      if (now - this.lastSeen >= 1000) this.lastText = undefined;
      return;
    }
    this.misses = 0;
    const duplicate = this.lastText === result.text;
    this.lastText = result.text;
    this.lastSeen = now;
    if (!duplicate) this.options.onScan(result);
  };

  private capture(): QrResult | null {
    const { videoWidth, videoHeight } = this.video;
    // Sample the full field of view. Occasionally resolve smaller or denser symbols.
    const limit = this.misses % 5 === 4 ? 1280 : 640;
    const scale = Math.min(1, limit / Math.max(videoWidth, videoHeight));
    const width = Math.max(1, Math.round(videoWidth * scale));
    const height = Math.max(1, Math.round(videoHeight * scale));
    const { canvas } = this.context;
    if (canvas.width !== width) canvas.width = width;
    if (canvas.height !== height) canvas.height = height;
    this.context.drawImage(this.video, 0, 0, width, height);
    const result = decode(this.context.getImageData(0, 0, width, height));
    if (!result || scale === 1) return result;
    const unscale = ({ x, y }: Point): Point => ({ x: x * videoWidth / width, y: y * videoHeight / height });
    const [a, b, c, d] = result.corners;
    return { ...result, corners: [unscale(a), unscale(b), unscale(c), unscale(d)] };
  }
}
