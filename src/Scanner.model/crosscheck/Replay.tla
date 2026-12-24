---- MODULE Replay ----
EXTENDS Scanner, Traces, Sequences
VARIABLE run, step

Observed == <<phase, src, IF request = 0 THEN 0 ELSE 1, live, released, errors>>

Act(name, i) ==
    CASE name = "Start"         -> Start(i)
      [] name = "Unsupported"   -> Unsupported(i)
      [] name = "Grant"         -> Grant(i)
      [] name = "Deny"          -> Deny(i)
      [] name = "Played"        -> Played(i)
      [] name = "PlayFailed"    -> PlayFailed(i)
      [] name = "Frame"         -> Frame(i)
      [] name = "CaptureFailed" -> CaptureFailed(i)
      [] name = "Ended"         -> Ended(i)
      [] name = "Pause"         -> Pause
      [] name = "Resume"        -> Resume
      [] name = "Stop"          -> Stop
      [] name = "TakeOver"      -> TakeOver
      [] name = "Detach"        -> Detach

Begin == Init /\ run \in DOMAIN Traces /\ step = 0

\* One deterministic path per recording. A disabled event is a deadlock.
Advance ==
    /\ UNCHANGED run
    /\ IF step = Len(Traces[run])
       THEN UNCHANGED <<step, vars>>
       ELSE LET event == Traces[run][step + 1] IN
            /\ step' = step + 1
            /\ Act(event[1], event[2])

Matches == step = 0 \/ Observed = Traces[run][step][3]

\* Legal traces alone cannot catch a model that also accepts impossible events.
Available ==
    \A i \in Ids :
        /\ (ENABLED Start(i)) = (phase[i] = "unused" /\ (i = 1 \/ phase[i - 1] # "unused"))
        /\ (ENABLED Unsupported(i)) = (ENABLED Start(i))
        /\ (ENABLED Grant(i)) = (phase[i] = "camera")
        /\ (ENABLED Deny(i)) = (phase[i] = "camera")
        /\ (ENABLED Played(i)) = (phase[i] = "play")
        /\ (ENABLED PlayFailed(i)) = (phase[i] = "play")
        /\ (ENABLED Frame(i)) = (i \in live /\ request # 0)
        /\ (ENABLED CaptureFailed(i)) = (ENABLED Frame(i))
        /\ (ENABLED Ended(i)) = (i \in live)
====
