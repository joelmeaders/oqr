---- MODULE ScannerClients ----
EXTENDS ScannerSpec

\* Pause and resume keep the preview, and resume cannot start a stopped camera.
Preview ==
    /\ Pause \/ Resume => UNCHANGED <<session, stream, src, live, released, phase, errors>>
    /\ Pause => paused' /\ request' = 0
    /\ Resume => ~paused' /\ request' = stream

Playback(i) ==
    /\ Start(i) => session' = i /\ phase'[i] = "camera" /\ live' = {}
    /\ Grant(i) /\ session = i => src' = i /\ live' = {i} /\ phase'[i] = "play"
    /\ Played(i) /\ session = i =>
       /\ phase'[i] = "resolved" /\ live' = {i}
       /\ request' = IF paused THEN 0 ELSE i

ClientStep == Preview /\ (\A i \in Ids : Playback(i))
ClientContract == [][ClientStep]_vars
====
