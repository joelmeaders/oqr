---- MODULE ScannerSpots ----
EXTENDS ScannerClients

LateGrant == [][
    session = 2 /\ stream = 2 /\ Grant(1) =>
        live' = {2} /\ released' = {1} /\ phase'[1] = "resolved" /\ UNCHANGED src
]_vars

StopDuringPlay == [][
    session = 1 /\ phase[1] = "play" /\ src = -1 /\ Stop =>
        src' = -1 /\ released' = {1} /\ live' = {} /\ request' = 0
]_vars

Denied == [][session = 1 /\ Deny(1) => phase'[1] = "rejected" /\ errors' = {}]_vars
====
