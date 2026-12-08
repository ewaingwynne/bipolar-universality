# S7-M — assembly of Cor 7.3 and Cor 1.11 (frozen anchors `cor_7_3`, `cor_1_11`)

Project: `/home/ewain/bipolar-universality` (read `CLAUDE.md`). Paper: Cor 7.3 ("follows from Lemmas 7.5–7.8" via
Lemma 7.4; `source/paper.txt` ~L5015) and the derivation of Cor 1.11 from Cor 7.3 (`paper.txt` L4790–4812:
`C_r/C̃_r ≤ M`, `dP̃/dP ≤ M²`, `C̃(δ) = C(δ/M²)`). Design: `review/plans/section7-design.md` §2.9.

## Frozen statements (DRAFT_SORRY; do NOT import them or their providers)
Read `BipolarUniversality/Frozen/Anchors/cor_7_3.lean` and `cor_1_11.lean`. Both quantify over a class `m` and use
the class-level `geodLen? XDPKind.ldp/sdp` (bipolar-busemann `Frozen/Geodesic/geodLen_opt.lean`: geodesic length
source → sink of the class) and, in bullet 3, map-level `IsSourceV`, `IsRightBdyVtx` and `XDPKind.sdp.dist` on
`MapVertex M.1` for every representative `M`.

## Inputs (all committed, namespace `BipolarUniversality.Section7`)
- `lemma_7_4_law` (`HatPairLaw.lean`): atoms `μ {HatPairIs r ζ p} = uTiltedLaw W r {p}` + a.s. totality; a quadrant
  law μ exists (e.g. `zl_br1_isQuadrantLaw W` / `quadLaw_*` in `HatTransfer.lean`).
- `lemma_7_5` (`HatLdpUpper.lean`), `lemma_7_6` (`HatLdpLower.lean`), `lemma_7_7` (`HatSdpLower.lean`, with
  `IsLRHeadVtx`), all stated on the hat stage `stageN ζ k`, `hatTauR r ζ = k+1`, source `endId ζ 0 false`,
  sink `endId ζ k true`.
- Lemma 7.8 is being finished by another worker (`HatSdpUpper*.lean`). **Write `cor_7_3_of_lemma_7_8`** taking as a
  hypothesis `h78` the exact Lemma 7.8 statement (in `briefs/S7-L8b.md`, target 2, quantified `∀ W μ, IsQuadrantLaw
  W 0 μ → ∀ ε > 0, ∃ A > 1, …`, or for the fixed `W` — your choice, whichever the proof needs). The orchestrator
  plugs in `lemma_7_8` afterwards.
- Class invariance and KIso transfer: `HatRevReflInvariance.lean` (`ulDist_eq_of_KReps`, `UL_length_eq_of_KReps`),
  `HatRevReflKIso.lean`, `HatRevReflIsoDist.lean`, `HatRevReflIsoCorr.lean`; bipolar-busemann `KIso`, `KReps`,
  `geodLen?` API (search its `Internal/` for lemmas relating `geodLen?` to stage distances via `KIso`, e.g. from
  the proof of its own Boltzmann corollaries).

## Targets (files `Internal/Section7/Cor73*.lean`, `Cor111*.lean`, ≤ 1500 lines each)
1. **Stage ↔ class translation**: for a hat stage `s` with `KReps s c`: `geodLen? XDPKind.ldp c = some h ↔`
   (stage LDP source→sink = h), same for sdp; bullet 3: for every representative `M` of `c`, a stage pair
   (source, `IsLRHeadVtx` y) with SDP ≥ N gives `s y : MapVertex M.1` with `IsSourceV`, `IsRightBdyVtx` and
   `sdp.dist ≥ N`.
2. **`cor_7_3_of_lemma_7_8`** with the conclusion of `cor_7_3` verbatim: transfer the four hat-stage events (7.5–7.8,
   each with `δ/4`) to `uTiltedLaw W r` through the atoms (events of `ζ` that depend only on the marked class), take
   `C = max` of the four constants, union bound. Note `geodLen?` as `some h` with both bounds ⇔ 7.5 + 7.6 (with
   ceil/floor arithmetic: `C⁻¹ r^{2/dL} ≤ h` from `⌈A⁻¹ r^{2/dL}⌉ ≤ h` etc.).
3. **`cor_1_11_of_cor_7_3`**: from the `cor_7_3` conclusion (as a hypothesis for all δ), prove the `cor_1_11`
   conclusion verbatim: `leftTiltedLaw W r` is the mark-marginal-reweighting; show
   `leftTiltedLaw W r S ≤ M² · uTiltedLaw W r (mark⁻¹ ... )` for class events `S`, with `M` from the
   `U(ℓ)/(ℓ+1)` sandwich (`(ℓ+1)/μ_ladder ≤ U(ℓ) ≤ ℓ+1`; search bipolar-busemann `Renewal.lean`/`CondWalk` for
   these bounds; read `Frozen/Defs/leftTiltedLaw.lean` and `uTiltedLaw.lean` for the exact normalisations).
4. For both, write the final proof-term files only once the conditional versions build:
   `Internal/Section7/Cor73Final.lean` with `cor_7_3_proof` (statement copied verbatim from the anchor, renamed) :=
   `cor_7_3_of_lemma_7_8 lemma_7_8 …` if `lemma_7_8` exists by then, otherwise stop at the conditional version;
   similarly `Cor111Final.lean` with `cor_1_11_proof`. Check statement equality by whitespace-normalised diff.

Land finished sorry-free pieces; report exact remaining statements if blocked. Do not touch `HatSdpUpper*.lean`.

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

