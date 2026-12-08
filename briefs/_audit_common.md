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
