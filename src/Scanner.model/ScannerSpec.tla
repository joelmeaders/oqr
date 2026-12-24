---- MODULE ScannerSpec ----
EXTENDS Scanner

TypeOK ==
    /\ phase \in [Ids -> {"unused", "camera", "play", "resolved", "rejected"}]
    /\ session \in Ids \cup {0}
    /\ stream \in Ids \cup {0}
    /\ paused \in BOOLEAN
    /\ released \subseteq Ids
    /\ errors \subseteq released

\* Only the latest start can own a live camera or schedule a frame.
Ownership ==
    /\ live = {stream} \ {0}
    /\ live \cap released = {}
    /\ src \in {-1, 0, stream}
    /\ request \in {0, stream}
    /\ paused => request = 0
    /\ stream # 0 => stream = session /\ phase[stream] \in {"play", "resolved"}
    /\ session # 0 =>
       /\ phase[session] \in {"camera", "play", "resolved"}
       /\ \A i \in Ids : i > session => phase[i] = "unused"
       /\ (phase[session] = "camera") = (stream = 0)
       /\ phase[session] = "resolved" /\ ~paused => request = session

\* Stopping or replacing a session releases its stream and preserves any unrelated preview.
Cleanup ==
    /\ released \subseteq released'
    /\ stream # 0 /\ session' # session => stream \in released'
    /\ Stop => session' = 0 /\ live' = {} /\ request' = 0 /\ src' = (IF src = -1 THEN -1 ELSE 0)
    /\ src = -1 /\ src' # -1 => Detach \/ (\E i \in Ids : Grant(i) /\ session = i)

\* A superseded reply settles quietly and any late stream is released.
Cancelled(i) ==
    session # i =>
        /\ Grant(i) => i \in released'
        /\ Grant(i) \/ Deny(i) \/ Played(i) \/ PlayFailed(i) =>
           /\ phase' = [phase EXCEPT ![i] = "resolved"]
           /\ UNCHANGED <<session, stream, src, request, paused, live, errors>>

\* Current startup failures reject, and runtime failures release the stream and report the error.
Failures(i) ==
    /\ Unsupported(i) \/ (session = i /\ (Deny(i) \/ PlayFailed(i))) =>
       /\ phase'[i] = "rejected" /\ session' = 0
       /\ UNCHANGED errors
    /\ Ended(i) \/ CaptureFailed(i) =>
       /\ session' = 0 /\ i \in released'
       /\ errors' = errors \cup {i}
       /\ UNCHANGED phase

SafeStep == Cleanup /\ (\A i \in Ids : Cancelled(i) /\ Failures(i))
Safety == [][SafeStep]_vars
====
