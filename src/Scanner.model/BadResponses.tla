---- MODULE BadResponses ----
EXTENDS ScannerClients
VARIABLE trial, done

\* These event outcomes must fail the contracts even though the real model never produces them.
Off == [phase |-> <<"unused","unused">>, session |-> 0, stream |-> 0, src |-> 0,
        request |-> 0, paused |-> FALSE, live |-> {}, released |-> {}, errors |-> {}]
Waiting == [Off EXCEPT !.phase[1] = "camera", !.session = 1]
Playing == [Waiting EXCEPT !.phase[1] = "play", !.stream = 1, !.src = 1, !.live = {1}]
Active == [Playing EXCEPT !.phase[1] = "resolved", !.request = 1]
Stopped == [Off EXCEPT !.phase[1] = "resolved", !.released = {1}]
CancelledStart == [Waiting EXCEPT !.session = 0]
Trials == <<
    <<"orphan", Active, [Active EXCEPT !.session = 0]>>,
    <<"replace", Active, [Waiting EXCEPT !.session = 2, !.phase = <<"resolved","camera">>]>>,
    <<"stop", Active, [Active EXCEPT !.src = 0]>>,
    <<"wrong preview", [Off EXCEPT !.src = -1], Off>>,
    <<"late leak", CancelledStart, [Off EXCEPT !.phase[1] = "resolved"]>>,
    <<"late reject", CancelledStart, [Off EXCEPT !.phase[1] = "rejected"]>>,
    <<"wrong error", Waiting, [Off EXCEPT !.phase[1] = "rejected", !.errors = {1}]>>,
    <<"silent failure", Active, Stopped>>,
    <<"retained", Active, [Active EXCEPT !.errors = {1}]>>,
    <<"resume", [Active EXCEPT !.paused = TRUE, !.request = 0], [Active EXCEPT !.request = 0]>>,
    <<"unscheduled", Playing, [Active EXCEPT !.request = 0]>>,
    <<"paused frame", [Playing EXCEPT !.paused = TRUE], [Active EXCEPT !.paused = TRUE]>>,
    <<"detached", Waiting, [Playing EXCEPT !.src = 0]>>
>>

At(s) == /\ phase = s.phase /\ session = s.session /\ stream = s.stream /\ src = s.src
         /\ request = s.request /\ paused = s.paused /\ live = s.live
         /\ released = s.released /\ errors = s.errors
To(s) == /\ phase' = s.phase /\ session' = s.session /\ stream' = s.stream /\ src' = s.src
         /\ request' = s.request /\ paused' = s.paused /\ live' = s.live
         /\ released' = s.released /\ errors' = s.errors

\* BadResponses.cfg substitutes event labels for model actions so a faulty
\* outcome still triggers the relevant promise about that action.
Event == Trials[trial][1]
AtStop == Event \in {"stop", "wrong preview"}
AtGrant(i) == i = 1 /\ Event \in {"late leak", "detached"}
AtPlayed(i) == i = 1 /\ Event \in {"unscheduled", "paused frame"}
AtDeny(i) == i = 1 /\ Event \in {"late reject", "wrong error"}
AtEnd(i) == i = 1 /\ Event = "silent failure"
AtFailure(i) == i = 1 /\ Event = "retained"
AtResume == Event = "resume"

Begin == /\ trial \in DOMAIN Trials /\ done = FALSE /\ At(Trials[trial][2])
Advance == /\ UNCHANGED trial
           /\ IF done THEN UNCHANGED <<done,vars>> ELSE done' = TRUE /\ To(Trials[trial][3])
OrphanRejected == done /\ Event = "orphan" => ~Ownership
Rejected == [][~done /\ done' /\ Event # "orphan" => ~(SafeStep /\ ClientStep)]_<<done,vars>>
====
