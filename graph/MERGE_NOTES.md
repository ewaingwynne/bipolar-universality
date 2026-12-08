# Orchestrator merge notes (M3)

Adjudications to apply when merging the slice packets (writer `orchestrator/opus-5.5/session-87d54917`).

1. `prop:4.6#route-x`: add DEPS `prop:1.7.i` (i.i.d. increments of X′, design step 6 of AUTO-10's Route X) and `prop:4.5`
   (P(E) > 0); EDGE locator: ERRATA AUTO-10.
2. `cor:4.8#route-x`: Route X derives Cor 4.8 by telescoping A + B plus the laws of Prop 4.6; replace the bypass DEPS by
   `prop:4.6`, `prop:4.5`, `eq:4.23` (+ the walk/telescoping inputs already present that are not in Prop 4.6's closure).
3. Remarks 2.2 / 2.4 (slice A uncertainty 1): attach as dependents only if a root consumes them; otherwise EXCLUDED
   "feeds no current root" (the relation c_L = c_ℓ/Γ(1−d_L/2) is proved inside `thm:1.9.va#eq1.14`).
4. Roots about X/Y depend on `prop:1.5` / `prop:4.2.exists_*` (topology identifying the object): keep (slices A, B unc. 4).
5. Slice B folded displays: alias `eq:4.3`,`eq:4.4` → `def:4.1`; `eq:4.5` → `prop:4.3.ldp`; `eq:4.6` → `prop:4.3.sdp`;
   `eq:4.7` → `def:tauNeg`; `eq:4.8` → `def:EEvent` in any cross-slice reference.
6. Deduplicate ext IDs across slices (e.g. `ext:standard-strong-markov`, `ext:bgw26a-lem4.4`, `ext:bgw26a-lem2.15`).
