# Brief D-B — design spike: harmonic-analysis toolkit for Prop 5.7 (and Props 5.5/5.6, 6.8/6.9, Lemmas 5.8/6.10)

Goal: a reviewed, Lean-level design for the generic complex/harmonic analysis of §§5–6. Deliver the exact frozen
statement candidates of Prop 5.7 (two anchors, AUTO-2: (a) continuous extension to 0 under (i)–(iii); (b) the
gradient bound under (i)–(iv)), plus an infrastructure route and packet list from Mathlib (pin `9d581dff`). No
production Lean code.

Read first: `CLAUDE.md`, `PLAN.md` §§3, 6, `ERRATA.md` (AUTO-2..4, AUTO-6), `review/M0-survey-analysis.md`
(Mathlib coverage: harmonic API, disk Poisson formula, removable singularities, Cauchy estimates,
`Complex.exists_continuousOn_eqOn_exp_comp`), `review/source-audit/S2.md` (G5–G8: Prop 5.7 needs the half-plane
Poisson integral, Schwarz reflection for harmonic functions, annulus Laurent expansion, interior gradient
estimates; the o(1/|z|) hypothesis is sharp), `review/source-audit/S3.md` (how §6 uses Prop 5.7). Paper:
`source/universality.pdf` §5.3 (pp. 46–53; `paper.txt` L2854–3308) and the uses in §6 (Props 6.8–6.9, Lemma 6.10).
Mathlib sources: `.lake/packages/mathlib/Mathlib/Analysis/{Complex,Calculus,InnerProductSpace}/**` (search for
`Harmonic`, `Poisson`, `circleIntegral`, `removable`, `Laurent`, `cauchyPowerSeries`, `HasDerivAt`, `fderiv`).

Deliver `review/plans/harmonic-design.md` with:
1. **Exact statements** of Prop 5.7 (a) and (b) as Lean declarations, faithful to the PDF, including footnote 20
   and the meaning of D⁺, D°, ∇. Choose the carrier (functions ℂ → ℝ, the gradient as `fderiv ℝ S z`, or
   `‖fderiv ℝ S z‖`) and justify the choice against the source. Write them in `.lake/probes/harmonic/*.lean` with
   `sorry` bodies and check that they elaborate:
   `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; lake env lean .lake/probes/harmonic/<File>.lean`.
   Copy the elaborated text verbatim into the doc. Use `module` headers like the project's files.
2. **Route**: compare at least two proofs at Lean granularity: (A) the paper's (half-plane Poisson integral plus
   reflection); (B) a route that maps the half-disk to the disk or uses Schwarz reflection plus Mathlib's disk
   Poisson formula and removable singularities, avoiding the annulus Laurent expansion if possible. Give sizes
   and pick one. For each lemma, give the exact statement and which Mathlib declarations it uses (names verified
   by `#check` in a probe).
3. **Also cover** the Cauchy–Riemann gradient identity |∇U| = |∇V| for T = U + iV holomorphic, as used in
   Lemmas 5.8/6.10, and the integration-of-gradient step (FTC along the imaginary axis). Give Lean statements and
   Mathlib inputs.
4. **Packet list**: bounded Sonnet packets (≤ about 1,500 lines each) with owned files under
   `BipolarUniversality/Infrastructure/Harmonic/`, dependencies, sizes, risks and order. Mark Fable candidates.
5. **Numerics** (optional): a `tools/ref/harmonic_*.py` sanity check of any quantitative claim, e.g. the gradient
   bound exponent on an explicit example such as Im(z^a) or the sharpness example from S2.
6. **Risks and open questions.**

Hard rules: write only `review/plans/harmonic-design.md`, `tools/ref/harmonic_*.py`, and probe files under
`.lake/probes/harmonic/` (delete the probes at the end, after copying their elaborated text into the doc). Never
edit anything else, never edit `.lake/packages/`, no `lake build` of whole projects, no `lake clean`, no commits, no
subagents. Use the full budget and write the doc incrementally.
