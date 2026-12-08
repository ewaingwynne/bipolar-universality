# Brief S7-D — §7: long-path lemma and the LDP lower bound of Cor 1.12

Design: `review/plans/section7-design.md` §0, §1.2, §2.1 step 1 (a)–(c), §3 items T1, T2, §4.1 row **S7-D**; paper §7
(`source/paper.txt` L4570–L5222) and BG25 §7 (`source/secondary/`, Lemmas 7.1, 7.2; L5205–6109 of the transcript).
Template (read, never import): DLQG1 `Paper/Section7/{LongPath*,CellLDPLower*}` (triangulations only).

Goal (internal; no anchor sealed here): the lower half of the frozen `cor_1_12` (read
`Frozen/Anchors/cor_1_12.lean`, DRAFT_SORRY, never import it): `∀ δ ∈ (0,1), ∃ C > 1, ∀ n ≥ 1,
1 − δ/2 ≤ P(∃ x y : StageVtx (stage ξ 0 n), ⌈C⁻¹ n^{1/dL}⌉ ≤ XDPKind.ldp.dist x y)`. State it with exactly the
frozen event's left conjunct so the assembly packet can intersect events.

Route (design §2.1 step 1): (a) deterministic long-path lemma: in M_{0,τ_{−k}} there is a directed path of length
≥ max(X(−l) − X(−k), 0) (X the LDP Busemann function along x_k; geodesic coalescence from busemann's leftmost-geodesic
machinery (`qGeod*`, `coalescence?`, sealed `lemma_2_13_*`), embeddings `QEmb`/`HalfToPlaneAt`); (b) the increments
X(−k+1) − X(−k) are i.i.d. (`prop_1_7_i/ii`, sealed) with the lower tail P(X(0) − X(−1) > x) ≥ c₁ x^{−dL/2} for x ≥ 1
(from the sealed `thm_1_9_va` (1.15) plus monotonicity, design T2); (c) with m ≈ A^{−dL/2+ε} n^{1/2} negative ladder
steps, P(τ_{−(m+1)} ≤ n) ≥ 1 − cA^{−dL/2+ε} (committed `Infrastructure/Walk7/*`, `Internal/Section7/StepWalkTails.lean`:
`exists_ladderTime_tail`, `lawN_ladderTime_tail`, tightness).

Committed API to reuse (read docstrings): `Internal/Section7/{Cell,CellEmbed,CellReach,LiveIndex,BdyTimes,
StepWalkTails,BusemannSup}.lean` (embeddings `stageEmb`/`halfEmb`/`planeEmb` with LDP monotonicity
`planeEmb_ldp_le` etc., live index merge identities, LL/LR boundary times, reachability), `Infrastructure/Walk7/*`,
`Internal/FuncEq/{ReachClosed,Locality}.lean`. Another worker concurrently writes `Internal/Section7/Reversal*.lean` —
do not touch.

Files: new only, `Internal/Section7/{LongPath*,CellLdpLower*}.lean`, each ≤ 1500 lines; drafts in `.lake/probes/s7d/`.
Probe axioms of every new public theorem; run `python3 -I tools/name_clash.py`. If it does not fit, land a clean prefix
(the deterministic long-path lemma first) and report exact statements of what remains. Report as hard rule 10 requires.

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

