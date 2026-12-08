# Brief S5-B — Theorem 1.9 (va): LDP tail asymptotics

Goal: prove `thm_1_9_va_proof` (namespace `BipolarUniversality.Sec5`, new files under `Internal/Sec5/`, e.g.
`Tauberian.lean`, `Thm19vaTails.lean`, `Thm19va.lean`), with binders and conclusion textually identical to
`Frozen/Anchors/thm_1_9_va.lean` (DRAFT_SORRY: do not import it). Paper: §5.4, `source/paper.txt` L3355–L3536 (PDF
pp. 53–56; check every constant against the PDF: cL = cℓ/Γ(1 − dL/2), the f-tail constants σLσR/(2ν(east)) and
−ρσLσR/ν(east)).

## Inputs (sealed — import freely)
- `BipolarUniversality.prop_2_1` (Laplace expansions (2.2)/(2.3), shared cℓ), `prop_4_5` (P(E^k_ij)),
  `cor_4_8` (conditional law of X(0) − X(−1) given E^k_ij as −Y(i+1−k) + X(j+1) for independent copies),
  `prop_4_6`; busemann sealed `thm_1_7_*`, `prop_1_8_*` (i.i.d. increments, independence of X and Y, existence of a
  measurable Y: `prop_1_8_exists_y`). The anchor has only X; build the Y you need from the busemann existence
  anchor / canonical `busLimY` (see `Internal/FuncEq/BCLeft.lean`, `Prop46.lean` for `ae_X_eq`, `ae_Y_eq`).
- **Lemma 5.9 (Tauberian below one, Laplace form).** DLQG1's Karamata machinery is already compiled in the
  dependency. Orchestrator authorization (AUTO-17): you may import `DirectedDistances.Tauberian.<M>` for any M that
  has a built `.olean` in `.lake/packages/DirectedDistances/.lake/build/lib/lean/DirectedDistances/Tauberian/`
  (e.g. `KaramataTauberian` — `tendsto_partial_sum_range_of_laplace_power_limit`, `MonotoneDensity`,
  `TailPowerTransfer`, `TauberianPower`; closures are DLQG1-only, checked with `tools/closure/clos.py`). **Never import
  a DLQG1 module without a built olean** (lake would try to compile it inside `.lake/packages/`, which is forbidden);
  check with `ls` first, and if a `lake build` output ever shows a `DirectedDistances` module being compiled, stop and
  report. Here Z = −(X(1) − X(0)) is ℕ-valued, which matches DLQG1's ℕ-sequence statements.

## Chain
(1.14): Lemma 5.9 applied to −(X(1) − X(0)) with (2.2); same for Y, (5.41). Then (1.15)–(1.16): Steps 1–4 of the
paper — tails of the i.i.d. sums S_a, T_b (5.42), conditional tails given (A, B) = (a, b) via `cor_4_8` (5.44)–(5.45),
the uniform bound (5.46) (Markov + truncated first moment from the tail), and dominated summation over (a, b) with
the weights P(E^k_ij) = ν(face i j)/ν(east) (`prop_4_5`), whose first moments give the constants (E[A], E[B] in terms
of σL, σR, ρ, ν(east): check the identities used on p. 56 and prove them from `Weights` moment facts).

Files: new only, ≤ 1500 lines each; drafts in `.lake/probes/s5b/`. Another worker writes `Internal/Sec6/` concurrently
— do not touch it. If the chain does not fit, land a clean building prefix (e.g. Lemma 5.9 + (1.14)) and report the
exact Lean statements of what remains. Report: `lake build` per module (and confirm no DirectedDistances module was
rebuilt), forbidden-construct grep, `python3 -I tools/name_clash.py`, `leanprobe axioms` for every main theorem, the
whitespace-normalized diff against the anchor.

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

