# Brief S6-C — Theorem 1.9 (vb) and (vb, centered): SDP tail asymptotics

Goal: prove `thm_1_9_vb_proof` and `thm_1_9_vb_centered_proof` (namespace `BipolarUniversality.Sec6`, new files
under `Internal/Sec6/`, e.g. `Tauberian611.lean`, `Lemma612.lean`, `Thm19vb*.lean`), with binders and conclusions
textually identical to `Frozen/Anchors/thm_1_9_vb.lean` and `thm_1_9_vb_centered.lean` (DRAFT_SORRY: do not import).
Paper: §6.4, `source/paper.txt` L4200–L4569 (PDF pp. 67–72; check every constant against the PDF:
cS = cs(dS/2 − 1)/Γ(2 − dS/2), the f-tail constants −ρσLσR/ν(east) and σLσR/(2ν(east)); ERRATA AUTO-7 explains the
split of (vb) into (1.18)–(1.20) and the centered statement (1.21)).

## Inputs (sealed or committed — reuse)
- Sealed: `BipolarUniversality.prop_2_3` (Laplace expansions (2.6)/(2.7)), `prop_4_5`, `prop_4_6`, `cor_4_8`; busemann
  `thm_1_7_*`, `prop_1_8_*` (i.i.d. increments, independence of X and Y, `prop_1_8_exists_y` for a measurable Y; the
  anchors have only X). Canonical-version reductions: `Internal/FuncEq/Prop46.lean` (`ae_X_eq`, `ae_Y_eq`).
- Committed: `Sec6.zero_means` (Lemma 6.3: integrability and zero mean of X(1) − X(0), Y(1) − Y(0); in
  `Internal/Sec6/Prop23Proof.lean` / `ZeroMean*.lean`) — the second half of the centered statement is essentially this.
- **Lemma 6.11 (Tauberian above one).** AUTO-17 authorizes importing DLQG1's compiled
  `DirectedDistances.PaperProofs.AppendixA.TauberianAboveOne` (`tauberian_above_one`, characteristic-function form
  for ℕ-valued X) and `DirectedDistances.Tauberian.<M>` for any M with a built `.olean` in
  `.lake/packages/DirectedDistances/.lake/build/lib/lean/DirectedDistances/Tauberian/`. **Never import a DLQG1 module
  without a built olean**; if `lake build` ever compiles a `DirectedDistances` module, stop and report. The paper's
  Lemma 6.11 is in Laplace form; X(1) − X(0) + 1 is ℕ-valued. Choose the cheapest route (Laplace Karamata machinery
  of `DirectedDistances.Tauberian.KaramataTauberian` etc., or a Laplace → characteristic-function transfer).
  A concurrent worker is proving Lemma 5.9 (below one) in `Internal/Sec5/` — do not depend on its unfinished files.
- **Lemma 6.12** (one-sided Fuk–Nagaev-type bound for sums of i.i.d. centered variables bounded below with α-tails,
  α ∈ (1, 2)): prove it (L4230–). Check `Infrastructure/WalkTail/*` (Kolmogorov inequality, moments) for reusable
  pieces.

## Chain
(1.18) from (2.6) via Lemma 6.11 applied to X + 1; (6.33) for Y. Then (1.19)–(1.20) via Cor 4.8, Prop 4.5 and Lemma
6.12 (uniform bounds to sum over (a, b)), mirroring the LDP Steps 1–4 of §5.4 but with centered heavy tails.
Centered statement: integrability and zero mean of X(0) − X(−1) (via the Cor 4.8 decomposition, the E[A], E[B]
identities and the zero means of Y and X increments) and of X(1) − X(0) (`zero_means`).

Files: new only, ≤ 1500 lines each; drafts in `.lake/probes/s6c/`. Another worker writes `Internal/Sec5/`
concurrently — do not touch it. If the chain does not fit, land a clean building prefix (the centered statement and
Lemma 6.12 are good first targets) and report exact Lean statements of what remains. Report: `lake build` per
module (confirm no DirectedDistances module was rebuilt), forbidden-construct grep, `python3 -I tools/name_clash.py`,
`leanprobe axioms` for every main theorem, whitespace-normalized diffs against both anchors.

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

