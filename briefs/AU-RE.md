# Audit AU-RE

Audit id: `AU-RE`. Targets: prop_1_5 prop_1_7_i prop_1_7_ii prop_1_7_iii prop_1_7_iv prop_4_2_exists_y prop_4_2_exists_z prop_4_2_i prop_4_2_ii prop_4_2_iii prop_4_2_iv prop_4_2_law_z prop_4_2_v prop_4_7 lemma_3_5 def_1_10_prob def_1_10_wellDefined def_7_2_prob def_7_2_wellDefined example_baxter example_kangulation example_poset_edges example_poset_vertices example_schnyder example_strong_baxter example_triangulation (re-exports of [BGW26a] anchors, the definitional theorems of Defs 1.10/7.2, and the §1.4 examples per ruling R1).

# Post-seal audit (common instructions)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = /home/ewain/bipolar-universality`. You wrote none of
the code. Follow `~/.claude/skills/lean-statement-audit/SKILL.md` (read it in full first). Read `P/CLAUDE.md`,
`P/ERRATA.md` (rulings R1–R4, AUTO-1..18, errata E-*), and `P/STATUS.md`. Do not spawn subagents.

The statements were drafted and reviewed (two fresh ACCEPT reviews each, author packet M1-M2) before the freeze commit
`8a87e41` (tag `surface-v1`). This audit is the **post-seal** check required before the closure claim. For each target
anchor `thm.<name>.v1` (file `P/BipolarUniversality/Frozen/Anchors/<name>.lean`, provider
`P/BipolarUniversality/Internal/Anchors/<name>.lean`):

1. **Pin / seal integrity**: `git diff 8a87e41 -- BipolarUniversality/Frozen/Anchors/<name>.lean` changes only the proof
   body (between `-- FROZEN_ANCHOR_PROOF_BEGIN` and the end); manifest state `SEALED`; `python3 -I tools/leanprobe.py abi`
   matches the manifest.
2. **Declaration fidelity** (five-bin table of the skill: EXACT / SAFE-STRONGER / CONVENTION / WEAKER / EXCESS) against the
   pinned source (`P/source/paper.txt` with line numbers, checked against `P/source/universality.pdf` for formulas; for
   re-exports, also against the sealed bipolar-busemann anchor it re-exports). Elaboration check: `#print` with
   `set_option pp.explicit true` in a probe for anything whose quiver/carrier could mis-elaborate; run
   `python3 -I tools/quiver_scan.py`. Fail on EXCESS or WEAKER not covered by a ruling/AUTO entry.
3. **Inhabitation / non-vacuity**: hypotheses satisfiable for the real objects (e.g. `Weights` exist, `IsQuadrantLaw W 0 μ`
   has a solution, ranges like `0 < δ < 1` non-empty); events not trivially full.
4. **Axioms**: `python3 -I tools/leanprobe.py axioms BipolarUniversality.Frozen.Anchors.<name> BipolarUniversality.<name>`
   shows only `propext`, `Classical.choice`, `Quot.sound`.
5. **Provider sanity**: read the provider and skim the main proof modules it imports (follow `*_proof` / assembly
   theorems). Every conditional helper (`*_of_*` taking a hypothesis) is discharged by a theorem in the final term; no
   `Prop` package is assumed without a non-vacuity lemma; no DRAFT_SORRY anchor/provider imported (all are SEALED now, so
   just check nothing imports `Frozen/Anchors` other than providers' own re-exports as intended).

Probes in `P/.lake/probes/<your audit id>/`, deleted afterwards. No full builds (build single modules only if needed;
they are already built). Do not edit any tracked file except your output file; do not commit.

Output: `P/review/audits/<audit id>.md` with, per anchor: `SEAL`, `DECLARATION_FIDELITY` (with the table), `INHABITATION`,
`AXIOMS`, `PROVIDER`, `STATUS: PROVED | FAIL`, plus findings. Final message: one verdict line per anchor and findings.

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

