# Brief S7-B — §7: Lemma 7.4 (hat-pair law (7.7), edge count)

Design: `review/plans/section7-design.md` §0 items 5–7, §1.4 (statement candidates `hatTauR`, `ulVtx`, `zHatIdx`,
`HatPairIs`, Lemma 7.4 law/edges), §2.4 (route (a)–(e)), §4.1 row **S7-B**; paper §7.2–7.3 (`source/paper.txt`
L4570–L5222: Def 7.2, Lemma 7.4 and its proof, (7.7)); BG25 §7 (`source/secondary/`). Template (read, never import):
DLQG1 `PaperProofs/Section7/UIQBOTBoltzmann*`, `Section7/HitCoupling`.

Lemmas 7.4–7.8 are graph nodes, not frozen anchors: state them internally (namespace `BipolarUniversality.Section7`,
files `Internal/Section7/{HatPair*,HatEdges}.lean`) following §1.4, but the objects that appear in the frozen
`Frozen/Anchors/cor_7_3.lean` / `cor_1_11.lean` (read them; DRAFT_SORRY, never import) must be the frozen ones:
`MRightMarked`, `uTiltedLaw` (+ `instMeasurableSpaceMRightMarked`), `Rep`, `isoSetoid`, `geodLen?`, `IsRightBdyVtx`,
`IsSourceV`. The goal of this packet is what Cor 7.3 consumes:
1. (7.7): for `μ` with `IsQuadrantLaw W 0 μ` (non-vacuous: busemann `isQuadrantLaw_Phat`, sealed
   `exists_unique_quadrantLaw`), the marked hat pair (M̂^(r), ẑ(r)) built from the quadrant walk stopped at τ̂_r^R has law
   `uTiltedLaw W r` on `MRightMarked r`: `μ {ζ | HatPairIs r ζ p} = uTiltedLaw W r {p}` for every p, and a.s. totality.
2. Edge count: `∀ ε ∃ A ∀ r ≥ 1, P(A⁻¹ r² ≤ τ̂_r^R ≤ A r²) ≥ 1 − ε` (and vertex/edge counts of M̂^(r) as needed).

Route §2.4: (a) stopped h-transform identity dP̂/dP|_{F_τ} = U(L(τ)) 1_E (busemann `Internal/Section4/ZhatLawStop`,
`ZhatLawProb`, `isQuadrantLaw_Phat`); (b) persistent left-boundary vertices = heights 0..ℓ̂ (boundary time facts:
committed `BdyTimes.lean`; the UL/UR time characterisations are still open — prove what you need); (c) conditional law of
ℓ̂ via busemann `Phat_forever_ge_frozen` (BGW26a Lemma 3.10), giving the mark law (U(j) − U(j−1))/U(ℓ) — compare with the
frozen `uJump`/`uTiltedMass`/`weightRepJ` and the committed `Internal/Sec7Base/Def72*.lean` (`uTiltedTotal_eq`, U bounds);
(d) strong Markov at τ̂; (e) τ̂ tightness via sealed busemann `lemma_3_11` (conditioned FCLT) or the committed walk tails
(`StepWalkTails.lean`, `Infrastructure/Walk7/*`). Also useful: sealed `lemma_2_18` (used in `Internal/Sec7Base/`),
`Internal/Sec7Base/{Stopping,WaldStep}.lean`.

Another worker concurrently writes `Internal/Section7/{CellSdpExit*,CellSdpUpper*,Cor113}.lean` — do not touch.
Files: new only, each ≤ 1500 lines; drafts in `.lake/probes/s7b2/`. Probe axioms of every new public theorem; run
`python3 -I tools/name_clash.py`. If it does not fit, land a clean prefix and report exact statements of what remains
(this packet is large: (1) is the priority). Report as hard rule 10 requires.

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

