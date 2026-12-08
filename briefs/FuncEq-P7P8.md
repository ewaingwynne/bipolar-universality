# Brief Route X P7+P8 — first-step analysis and assembly: Prop 4.3 (LDP and SDP)

Goal: prove `prop_4_3_ldp_proof` and `prop_4_3_sdp_proof` in namespace `BipolarUniversality.FuncEq`, with
binders and conclusions **textually identical** to `BipolarUniversality/Frozen/Anchors/prop_4_3_ldp.lean` and
`prop_4_3_sdp.lean` (both DRAFT_SORRY: do NOT import them or their providers). Paper: proof of Prop 4.3,
`source/paper.txt` L2060–L2312 (PDF pp. 30–36; check every formula, in particular the conjugate bars of
(4.5)/(4.6), against the PDF).

## Route (adopted design, `review/plans/funceq-design.md` §1 items 8–10 and §8)
- **P7 (first-step analysis).** S := X(1) − Y(1) for the canonical Busemann functions. x₀ has no incoming edge
  (`source_no_in`) and λ₀ is the only edge of time < 1, so distances from v ≠ x₀ agree in M₀ and M₁ (use the
  reach-closed comparison of `Internal/FuncEq/ReachClosed.lean` / `Locality.lean`, not a literal map
  comparison). Cases (oracle F8, `tools/ref/funceq_locality.py`):
  Case 1, step 1 east: S telescopes into quantities of the shifted map; Case 2 (a face at the first time η the
  shifted walk exits, consuming λ₀); Case 3, step 1 a face: x₁ = y₁ and S = 0. Pin down the exact Lean
  statements from the paper's (4.18) argument; where the paper uses E^k_{ij} and Cor 4.8 / Prop 4.6, use the
  **sealed** `BipolarUniversality.prop_4_5`, `prop_4_6`, `cor_4_8` (or their `_proof`s in `Internal/FuncEq/`).
- **P8 (assembly).** Derive P(X(1) − Y(1) = m) as the ν-mixture of the case laws, multiply by e^{itm} and use
  independence (Busemann `prop_1_8_v`) to get the un-divided identity for all real t:
  PQ = ν(east) + Σ_{faces} ν(face x y)·P^{y+1}·Q^{x+1} with (P, Q) = (conj G, H) (LDP) / (G, conj H) (SDP),
  then choose r > 0 with G, H ≠ 0 on (−r, r) (continuity at 0, G(0) = H(0) = 1, `charFunG`/`charFunH` are
  characteristic functions) and divide, reaching the frozen `zpow` form with `st.vec`. Summability is part of
  the conclusion: prove it (ν is a probability measure, |G|, |H| ≤ 1 on ℝ, and handle the negative `zpow`
  exponents through the nonvanishing on (−r, r) — if a uniform bound is needed, shrink r so that |G|,|H| ≥ 1/2
  and use the exponential moment of ν from `Weights`; report what you used).
- Measurable versions: the anchors quantify over arbitrary measurable X, Y with Busemann a.e. hypotheses;
  reduce to the canonical `busLim`/`busLimY` exactly as `Prop46.lean` does (`ae_X_eq`, `ae_Y_eq`).

## Existing material (read first, reuse, do not duplicate)
`Internal/FuncEq/*`: `StageTau`, `ReachClosed`, `LeftBoundary`, `Locality`, `Entry*`, `BC*`, `YHat`, `WalkBlocks`,
`ZhatBlock`, `LawA`, `EntryPhi`, `Prop45`, `Prop46*`, `Cor48`. Busemann dependency internals listed in
`review/plans/funceq-design.md` §2 (strong Markov at τ: `map_shiftSeq_tau`, `strongMarkov_inter`; `prob_inter_shiftN`
in `Prop46K.lean` already does prefix/suffix independence without stopping-time machinery). Frozen defs
`Frozen/Defs/{charFunG,charFunH,EEvent}.lean`. Graph nodes `prop:4.3*`, `eq:4.18*` in `DEPGRAPH.md` (read-only).

## Files
New files only, under `BipolarUniversality/Internal/FuncEq/` (e.g. `FirstStep*.lean`, `Assemble*.lean`,
`Prop43.lean`), each ≤ 1500 lines. Do not edit existing FuncEq files (if one needs a small extra lemma, put it
in your own file). Draft in `.lake/probes/p7/`. Another worker writes `Internal/Sec5/` concurrently — ignore it.
If the full chain does not fit, land a clean building prefix (e.g. the three first-step cases) and report the
exact Lean statements of what remains.

## Verification to report
`lake build` of each new module; the forbidden-construct grep; `python3 -I tools/name_clash.py`;
`python3 -I tools/leanprobe.py axioms <Module> <Decl>` for both main theorems and the case lemmas; a
whitespace-normalized textual diff of both `_proof` statements against the anchor texts.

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

