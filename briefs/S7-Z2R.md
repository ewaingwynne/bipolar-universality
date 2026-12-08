# Brief S7-Z2 — §7 wave 2: reachability, live-vertex index, boundary times

Design: `review/plans/section7-design.md` §0, §1.2, §2.0 (I3, I4), §2.1–§2.2 Step 1, §4.1 row **S7-Z2**, §5 risk R1.
Committed wave-1 API (read the docstrings first): `Internal/Section7/{Cell,CellEmbed,StepWalkTails}.lean`
(`stageEmb`, `halfEmb`, `planeEmb` + distance monotonicity, `lowerBdyVtxList`/`upperBdyVtxList` with
`mem_*BdyVtxList_iff`, `stageN_boundary_length_le`, root lemmas) and `Infrastructure/Walk7/*` (ladder/hitting tails,
tightness, Kolmogorov). Internal infrastructure only; no anchor.

## Items
1. **Reachability (`Internal/Section7/CellReach.lean`)** — left open by wave 1. The literal "every vertex of the cell is
   reachable from x₀" is false (counterexample: `stageN ζ 1` with `ζ 0 = Step.face 1 0`). Prove the replacement the cell
   corollaries need: in `stage ξ 0 n` / `stageN ζ n` (with `Good`/`Inv` invariants of busemann `Internal/KMSW/*`), the tail
   of every present edge is reachable from a lower-boundary vertex, and from every present edge's head an upper-boundary
   vertex is reachable (by induction over KMSW steps). Check against design §2.1/§2.2 (and the frozen `cor_1_12`,
   `cor_1_13` statements, which quantify over all `StageVtx` pairs — note isolated vertices: `XDPKind.dist` of an
   unreachable pair is ⊥/⊤ by its definition; work out what the corollaries' events need for such pairs and report it).
2. **Live-vertex index (`LiveIndex.lean`)**: σ^L_0 = #{k ≥ 0 : τ_{−k} ≤ n}, σ^R_0 = |LR|, σ^R_n = 1 + |UR|; the index
   identities (7.14), (7.27) as statements about `xk ξ k` via `tauK` / [BGW26a, Lemma 4.3] (paper L4570–L5222 and BG25 §7
   in `source/secondary/`; check against the PDFs).
3. **Boundary times (`BdyTimes.lean`)**: time characterisations of the four boundary edges for the skip-up `KState`
   (P4 (i), (ii) = BG25 Lemma 3.6 (i), (ii)); τ_r = Ŝ_{τ̂_r^R} (G12) if it is a deterministic walk statement; boundary
   heights = walk values.

Reuse busemann (`Internal/KMSW/*`, `Internal/Infinite/*`, `Internal/Section4/*` incl. Lemma 4.3 files) and this project's
`Internal/FuncEq/{StageTau,LeftBoundary,ReachClosed}.lean`, `Internal/Sec7Base/Stopping.lean`.

Files: new only under `Internal/Section7/` (do not edit committed files; another worker concurrently writes
`Internal/Section7/BusemannSup.lean`, `SdpRegular.lean` and `Infrastructure/Walk7/Fluct*.lean` — do not touch those),
each ≤ 1500 lines; drafts in `.lake/probes/s7z2/`. Probe axioms of **every** new public theorem and run
`python3 -I tools/name_clash.py` to completion. Report as hard rule 10 requires, with exact statements of the main lemmas.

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

