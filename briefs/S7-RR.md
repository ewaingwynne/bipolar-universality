# S7-RR — reversal + reflection symmetry of the marked hat cell (Lemma 7.8 Step 2)

Project: `/home/ewain/bipolar-universality` (read `CLAUDE.md`). Paper: `source/universality.pdf` proof of Lemma 7.8
(`source/paper.txt` L4946–5017): "if we reverse the orientations of all the edges in (M̂(r), ẑ′(r)) and apply an
orientation-reversing homeomorphism, the image has the same law as (M̂(r), ẑ(r))". Design:
`review/plans/section7-design.md` I5 (`revRefl`, class level on `Mnlr`, weight invariant).

## What Lemma 7.8's assembly will consume (prove exactly this kind of statement)
Classes: `Mnlr n ℓ r` (bipolar-busemann `Frozen/Maps/Mnlr.lean`: quotient of `Rep n ℓ r` by `isoSetoid`), marked
pairs `MRightMarked r`, law `uTiltedLaw W r` with mass `uTiltedMass W p = uJump W j * W.c ^ n * weight W.ω c`
(`Frozen/Defs/uTilted*.lean`). Representing states: `KReps s c` (`Frozen/KMSW/KReps.lean`, via `KIso`). The hat
cell `stageN ζ k` (`hatTauR r ζ = k+1`) has left boundary = its upper-left chain `ulVtx s i`, `0 ≤ i ≤ |UL|`
(`Internal/Section7/HatPairDef.lean`), with `ulVtx s 0` = source, `ulVtx s |UL|` = sink, `UR = []`
(`hat_ur_nil` in `HatLdpLowerSink.lean`).

Targets (new files `Internal/Section7/HatRevRefl*.lean`, ≤ 1500 lines each):
1. An involution `revReflClass : Mnlr n ℓ r → Mnlr n ℓ r` (for all `n ℓ r`) induced by "reverse all edges, then
   mirror" on representatives, with `weight W.ω (revReflClass c) = weight W.ω c` (face types preserved: reversal
   swaps the left/right sides of each face, mirroring swaps them back) — so `uTiltedMass` transforms by changing
   only the mark law.
2. A distance/boundary transfer usable on hat stages: if `KReps s c` and `KReps s' (revReflClass c)` for hat stages
   `s, s'` (or any states with the hat-stage boundary structure: state the minimal hypotheses), then
   `|UL s'| = |UL s| = ℓ` and for `a b ≤ ℓ`, with `ulVtx s' a = some u`, `ulVtx s' b = some v`,
   `ulVtx s (ℓ-b) = some v'`, `ulVtx s (ℓ-a) = some u'`: `XDPKind.sdp.dist u v = XDPKind.sdp.dist v' u'` (and the
   same for `ldp` if free). Equivalently, a quiver anti-isomorphism between the two stages sending `ulVtx s' i` to
   `ulVtx s (ℓ - i)`.
   You will need: how `KIso s M` relates the stage quiver (`instQuiverStageVtx`, present edges) and `ulVtx` to the
   map `M`'s darts, tail/head and its left boundary (bipolar-busemann `Frozen/KMSW/KIso*`, `Frozen/Maps/leftLen`,
   `IsSourceV`, `IsSinkV`; search their `Internal/` for KIso transfer lemmas). A class-invariance lemma
   (distances between corresponding boundary vertices are the same for any two representing states) is part of
   this and is also needed for Cor 7.3, so prove it generally.

## Templates
- DLQG1 (allowed import `DirectedDistances.PlanarMap.MirrorMap`, see `Infrastructure/DLQG1Imports.lean`; other
  modules: read only, measure closure with `python3 -I tools/closure/clos.py` and ask before importing):
  `.lake/packages/DirectedDistances/DirectedDistances/PaperProofs/Section7/BoltzmannSDPUpperReversalClass.lean`
  (598 lines: `flipOrientation` + `.mirror` on `DirectedMapWithMissing`, `reverseMirrorVertex`, tail/head lemmas),
  `BoltzmannSDPUpperStoppedIso.lean`, `BoltzmannSDPUpperAssembly.lean`; `PlanarMap/MirrorMap.lean`.
- This project: `Internal/Section7/Reversal*.lean` (S7-R: `RevIso`, `revIso_stageN`, distance swap — the
  map-reversal for the walk; that is `revDual` with dual weights, not this one).

Implement; land finished, sorry-free files even if not all targets are done, and report the exact remaining
statements. If target 2's form is impossible as stated, give the closest true form and why. Another worker writes
`Internal/Section7/HatLdpLower*.lean` concurrently: do not touch it.

## Hard rules (verbatim)
## Hard rules (repeat verbatim in every worker brief; copy in `briefs/_hard_rules.md`)

1. Never edit a file under `BipolarUniversality/Frozen/`, `frozen-anchor-manifest.json`, `DEPGRAPH*.md`,
   `STATUS.md`, `ERRATA.md`, `PLAN.md`, `CLAUDE.md`, `PROVENANCE.md`, `lakefile.toml`, `lean-toolchain`,
   `lake-manifest.json`, or anything under `.lake/packages/`. If a frozen declaration looks wrong, stop
   and report.
2. No `sorry`, `admit`, `axiom`, `opaque` placeholders, `native_decide`, `implemented_by`, `@[extern]`,
   `unsafe`, or `set_option maxHeartbeats` (or any other heartbeat / recursion / debug override) anywhere
   in tracked files — never, not even for one command in a tracked file. Draft with `sorry` only in
   `.lake/probes/`. Unfinished work stays out of `BipolarUniversality/` or is reported as unfinished.
3. Never add a hypothesis to a source-facing statement to make a proof go through. A needed intermediate
   result is proved, not assumed. Conditional helpers get distinct names. A `Prop` package you define
   must come with a satisfiability (non-vacuity) lemma for the real objects.
4. Never import a frozen anchor that is in state `DRAFT_SORRY`, nor its provider module (see the
   manifest). Consume only sealed anchors, your own files, allowed dependency modules, and Mathlib.
5. Every Lean file is a `module`: `module`, imports (`public import` for anything statements need),
   module docstring `/-! … -/`, `public section` (`@[expose] public section` for source-facing
   definitions). `autoImplicit` is off project-wide.
6. At most 1500 lines per file. Split larger files.
7. Do not run `lake clean`, delete anything under `.lake/` except your own probes, or modify Mathlib or
   the dependencies. `.lake/packages/*` are hard links into other projects: never write there.
8. Do not commit; the orchestrator commits. Do not touch files you were not given.
9. Scratch and probe files go in `.lake/probes/` and are deleted after use.
10. Report exactly: files changed, approach, the exact commands run and their output, `#print axioms`
    for every new public theorem, and anything unproved or uncertain.
11. Do not spawn subagents.
12. Before defining a new global name, check it is not already used in this project or the imported
    dependency modules (duplicate names across modules block joint imports).
13. Import from DLQG1 only modules listed in `BipolarUniversality/Infrastructure/DLQG1Imports.lean`; any
    other DLQG1 module needs the orchestrator's OK (closure check). Objects defined in
    `BipolarBusemann/Frozen/` are reused, never redefined.

Gate note: no line of a tracked file may begin with the lowercase word `axiom` or `unsafe`, even inside
a docstring — `tools/check.sh` greps `^[[:space:]]*(axiom|unsafe)[[:space:]]`.

