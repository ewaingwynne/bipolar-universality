# Brief S7-E — §7: LDP upper bound and the assembly of Cor 1.12

Design: `review/plans/section7-design.md` §0, §1.2, §2.1 steps 2–3, §3 items T3, T4, §4.1 row **S7-E**, §5 (sign slip P8);
paper §7 (`source/paper.txt` L4570–L5222) and BG25 §7 Lemmas 7.3, 7.4 (`source/secondary/`). Template (read, never
import): DLQG1 `Paper/Section7/{LdpFluctuation,CellLDPUpper*}`, `CellLDPUpperBusemannBound`, `ShiftedBusemann`.

Goal: `cor_1_12_proof` (namespace `BipolarUniversality.Section7`), binders and conclusion textually identical to
`Frozen/Anchors/cor_1_12.lean` (DRAFT_SORRY — never import it). The lower half is committed:
`Section7.cellLdpLower` (`Internal/Section7/CellLdpLower.lean`) proves `1 − δ/2 ≤ P(left conjunct)` with the frozen
left conjunct verbatim. You prove the upper half — `1 − δ/2 ≤ P(∀ x y : StageVtx (stage ξ 0 n), ldp.dist x y ≤
⌊C n^{1/dL}⌋)` — and assemble (intersection of the two events, union bound, common C = max).

Upper-bound route (design §2.1 step 2): (a) Busemann sup-tightness — committed `Section7.busemannSup_ldp`
(`BusemannSup.lean`); (b) boundary lengths of the cell — committed `stageN_boundary_length_le`, `sigma_le_of_bound`
(`Cell.lean`, `LiveIndex.lean`) with the maximal bounds `lawN_maximal_L/R` (`StepWalkTails.lean`); (c) the Busemann
identities (7.15)–(7.17) on M_{0,∞} and on the shifted map M_{n,∞} (`shiftSeq ξ n`, its own `BusemannAlong`; stationarity
X_n =d X from shift invariance of `W.lawZ`), with one common target w, and the live-index merge identities
`left_merge_time`, `right_merge_time`, `planeVtx_left_merge`, `ae_planeVtx_*_merge` (`LiveIndex.lean`) to identify the
boundary vertices of M_{0,n} with those of M_{0,∞} and M_{n,∞}; sign slip P8: state equalities or absolute values;
(d) every LDP path in the cell runs from a lower-boundary vertex to an upper-boundary vertex (committed reachability
`CellReach.lean`: `lowReach_stageN`, `upReach_stageN`, `dist_ldp_eq_bot_iff`), so the cell diameter is bounded by
Busemann differences along the boundary. Small n: enlarge C (ldp ≤ n always).

Reuse: `Internal/Section7/{Cell,CellEmbed,CellReach,LiveIndex,BdyTimes,StepWalkTails,BusemannSup,LongPath*,
CellLdpLower*}.lean`, `Infrastructure/Walk7/*`, busemann `qGeod*`, `coalescence?`, sealed `lemma_2_13_*`, `prop_4_1`,
`thm_1_7_*`, this project's sealed `prop_1_5`, `prop_1_7_*`. Another worker concurrently writes
`Internal/Section7/Reversal*.lean` — do not touch.

Files: new only, `Internal/Section7/{CellLdpUpper*,Cor112}.lean`, each ≤ 1500 lines; drafts in `.lake/probes/s7e/`.
Probe axioms of every new public theorem; run `python3 -I tools/name_clash.py`; whitespace-normalized diff of
`cor_1_12_proof` against the anchor. If it does not fit, land a clean prefix and report exact statements of what
remains. Report as hard rule 10 requires.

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

