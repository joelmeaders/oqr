---- MODULE Scanner ----                                                    \* synth: One constructed QrScanner on one preview element.
EXTENDS Integers                                                           \* synth: 0 means absent, -1 means somebody else's preview.
CONSTANT MaxRequests                                                       \* synth: Bound the total number of starts, including failed starts.
Ids == 1..MaxRequests                                                      \* synth: Each start gets a fresh session ID and at most one distinct stream.

\* synth: Each browser reply includes the continuation up to the next await or return.
\* synth: Replies may arrive in any order or never. Aborting removes listeners but leaves promises pending.
\* synth: Track sets are stopped together. Frame cancellation is effective and browser cleanup calls succeed.
\* synth: A callback is identified by its owning stream. Frame timing, pixels, payloads and duplicate filtering are omitted.
\* synth: A runtime error records the callback or throw. Any subsequent user code is a separate action.
VARIABLES phase, session, stream, src, request, paused, live, released, errors  \* synth: Promise states, scanner fields, preview and observable effects.
vars == <<phase, session, stream, src, request, paused, live, released, errors>> \* synth: State tuple for replay and stuttering.

Init ==                                                                    \* synth: Before the first start.
    /\ phase = [i \in Ids |-> "unused"]                                    \* synth: No pending or settled promises.
    /\ session = 0                                                         \* src: private session?: AbortController;
    /\ stream = 0                                                          \* src: private stream?: MediaStream;
    /\ src = 0                                                             \* synth: A pre-existing preview can be supplied with TakeOver.
    /\ request = 0                                                         \* src: private request?: number;
    /\ paused = FALSE                                                      \* src: private paused = false;
    /\ live = {} /\ released = {} /\ errors = {}                           \* synth: No acquired tracks or runtime errors.

Schedule(pending, isPaused) ==                                              \* src: private schedule(): void {
    IF stream # 0 /\ ~isPaused /\ pending = 0                              \* src: if (this.stream && !this.paused && this.request === undefined) {
    THEN stream ELSE pending                                               \* src: this.request = this.video.requestVideoFrameCallback(this.frame);

Pause ==                                                                   \* src: pause(): void {
    /\ paused' = TRUE                                                      \* src: this.paused = true;
    /\ request' = 0                                                        \* src: if (this.request !== undefined) this.video.cancelVideoFrameCallback(this.request);
    /\ UNCHANGED <<phase, session, stream, src, live, released, errors>>    \* synth: Preserve the preview and pending starts.

Resume ==                                                                  \* src: resume(): void {
    /\ paused' = FALSE                                                     \* src: this.paused = false;
    /\ request' = Schedule(request, FALSE)                                  \* src: this.schedule();
    /\ UNCHANGED <<phase, session, stream, src, live, released, errors>>    \* synth: Resume can run during play().

Reset(nextSession) ==                                                      \* synth: stop() and any immediate replacement of the aborted session.
    /\ session' = nextSession                                              \* src: this.session?.abort();
    /\ request' = 0                                                        \* src: this.pause();
    /\ paused' = FALSE                                                     \* src: this.paused = false;
    /\ live' = live \ {stream}                                             \* src: this.stream.getTracks().forEach(track => track.stop());
    /\ released' = IF stream = 0 THEN released ELSE released \cup {stream}  \* synth: Retain the identity of each stopped stream.
    /\ src' = IF src = stream THEN 0 ELSE src                              \* src: if (this.video.srcObject === this.stream) this.video.srcObject = null;
    /\ stream' = 0                                                         \* src: this.stream = undefined;

Stop == Reset(0) /\ UNCHANGED <<phase, errors>>                             \* src: stop(): void {

Fresh(i) ==                                                                \* synth: Assign request IDs in invocation order.
    /\ phase[i] = "unused"                                                 \* synth: Each promise has a distinct slot.
    /\ \A j \in 1..(i - 1) : phase[j] # "unused"                           \* synth: No gaps in the trace.

Start(i) ==                                                                \* src: async start({ deviceId }: { deviceId?: string } = {}): Promise<void> {
    /\ Fresh(i)                                                            \* src: const session = new AbortController();
    /\ Reset(i)                                                            \* src: this.session = session;
    /\ phase' = [phase EXCEPT ![i] = "camera"]                             \* src: const stream = await cameras().getUserMedia({
    /\ UNCHANGED errors                                                    \* synth: Waiting for permission.

Unsupported(i) ==                                                          \* synth: Synchronous failure before the first await.
    /\ Fresh(i)                                                            \* src: const session = new AbortController();
    /\ Reset(0)                                                            \* src: this.stop();
    /\ phase' = [phase EXCEPT ![i] = "rejected"]                           \* src: throw error;
    /\ UNCHANGED errors                                                    \* synth: Startup errors settle the promise.

Grant(i) ==                                                                \* src: const stream = await cameras().getUserMedia({
    /\ phase[i] = "camera"                                                 \* synth: Deliver a pending camera reply once.
    /\ IF session # i                                                      \* src: if (signal.aborted) {
       THEN /\ released' = released \cup {i}                               \* src: stream.getTracks().forEach(track => track.stop());
            /\ phase' = [phase EXCEPT ![i] = "resolved"]                   \* src: return;
            /\ UNCHANGED <<stream, src, live>>                             \* synth: A late grant never gets attached.
       ELSE /\ stream' = i                                                 \* src: this.stream = stream;
            /\ live' = live \cup {i}                                       \* synth: The granted tracks now have an ended listener.
            /\ src' = i                                                    \* src: this.video.srcObject = stream;
            /\ phase' = [phase EXCEPT ![i] = "play"]                       \* src: await this.video.play();
            /\ UNCHANGED released                                          \* synth: No track stopped.
    /\ UNCHANGED <<session, request, paused, errors>>                       \* synth: Playback has yet to settle.

Played(i) ==                                                               \* src: await this.video.play();
    /\ phase[i] = "play"                                                   \* synth: Deliver a pending playback reply once.
    /\ request' = IF session = i THEN Schedule(request, paused) ELSE request \* src: if (!signal.aborted) this.schedule();
    /\ phase' = [phase EXCEPT ![i] = "resolved"]                           \* synth: Both return paths fulfill start().
    /\ UNCHANGED <<session, stream, src, paused, live, released, errors>>   \* synth: Keep the session and track listeners.

StartupError(i) ==                                                         \* src: } catch (error) {
    /\ IF session # i                                                      \* src: if (signal.aborted) return;
       THEN /\ phase' = [phase EXCEPT ![i] = "resolved"]                   \* src: if (signal.aborted) return;
            /\ UNCHANGED <<session, stream, src, request, paused, live, released>> \* synth: The old catch returns immediately.
       ELSE /\ Reset(0)                                                    \* src: this.stop();
            /\ phase' = [phase EXCEPT ![i] = "rejected"]                   \* src: throw error;
    /\ UNCHANGED errors                                                    \* synth: Record only runtime failures in errors.

Deny(i) == phase[i] = "camera" /\ StartupError(i)                           \* src: const stream = await cameras().getUserMedia({
PlayFailed(i) == phase[i] = "play" /\ StartupError(i)                      \* src: await this.video.play();

Frame(i) ==                                                                \* src: private readonly frame = (now: number): void => {
    /\ request = i                                                         \* synth: The browser consumes the scheduled callback.
    /\ request' = Schedule(0, paused)                                      \* src: this.schedule();
    /\ UNCHANGED <<phase, session, stream, src, paused, live, released, errors>> \* synth: A skipped or successful capture.

Fail(i) ==                                                                 \* src: private fail(error: unknown): void {
    /\ Reset(0)                                                            \* src: this.stop();
    /\ errors' = errors \cup {i}                                           \* src: if (this.options.onError) this.options.onError(error);
    /\ UNCHANGED phase                                                     \* synth: Any pending play() will settle separately.

CaptureFailed(i) ==                                                        \* src: result = this.capture();
    /\ request = i                                                         \* synth: The frame's replacement callback is canceled by fail().
    /\ Fail(i)                                                             \* src: this.fail(error);

Ended(i) ==                                                                \* src: track.addEventListener("ended", () => {
    /\ i \in live /\ session = i                                           \* src: }, { signal });
    /\ Fail(i)                                                             \* src: this.fail(new DOMException("Camera disconnected", "NotReadableError"));

ReplacePreview(value) ==                                                   \* synth: Another consumer writes video.srcObject independently.
    /\ src' = value                                                        \* synth: The browser can still deliver pending events.
    /\ UNCHANGED <<phase, session, stream, request, paused, live, released, errors>> \* synth: No scanner fields change.

TakeOver == ReplacePreview(-1)                                             \* synth: Attach an unrelated source.
Detach == ReplacePreview(0)                                                \* synth: Clear the preview externally.

Next ==                                                                    \* synth: Interleave atomic handlers without fairness.
    \/ Pause \/ Resume \/ Stop \/ TakeOver \/ Detach                       \* synth: Calls and external preview changes.
    \/ \E i \in Ids :                                                      \* synth: Identify the start associated with this event.
        \/ Start(i) \/ Unsupported(i)                                      \* synth: Calls to start().
        \/ Grant(i) \/ Deny(i) \/ Played(i) \/ PlayFailed(i)               \* synth: Asynchronous continuations.
        \/ Frame(i) \/ CaptureFailed(i) \/ Ended(i)                        \* synth: Frame or track callbacks.

Spec == Init /\ [][Next]_vars                                               \* synth: Include periods with no scanner events.
====                                                                       \* synth: End of the model.
