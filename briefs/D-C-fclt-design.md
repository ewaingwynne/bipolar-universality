# Brief D-C — design spike: Theorem 1.6 (heavy-tailed FCLT, local Skorokhod topology on ℝ)

Goal: a Lean-level design for Thm 1.6 (LDP and SDP), from Prop 1.7 (bipolar-busemann `thm_1_7_*`) and Thm 1.9
(tail asymptotics, a separate anchor) to convergence in law of t ↦ k^{−2/d} X(⌊kt⌋). Deliver the exact frozen
statement candidates and a packet list. No production Lean code.

Read first:
- `CLAUDE.md`, `PLAN.md` §§5–6, `ERRATA.md`.
- `review/approvals/next-packet-pending.md`: the Thm 1.6 items (negative-time convention, stable-law predicate,
  statement strength).
- `review/M0-survey-analysis.md` §§ on Thm 1.6 (DLQG1: skewed-stable fdd convergence, window tightness for α < 1
  and 1 < α < 2, whole-line gluing, `CadlagLocalZero`, `wholeLineGlueZero`, `StablePartitionLaw`; UST:
  `heavyTail_twoSided_fclt` for α = 3/2; import-closure sizes).
- `review/source-audit/S1.md` (Thm 1.6 findings, Q1/Q2, skewness sign checks).
- Paper: `source/universality.pdf` pp. 8–9 (Thm 1.6, footnote 8, Prop 1.7, Thm 1.9, proof of Thm 1.6).
- DLQG1 sources: `.lake/packages/DirectedDistances/DirectedDistances/**` (`thm_busemann_conv` and its proof under
  `PaperProofs/Section1`, `Probability/*Stable*`, `*Window*`, `*WholeLine*`, `*Cadlag*`), plus
  `~/ext-src/dlqg1/CORRESPONDENCE.md` and `docs/ERRATA-AND-DEVIATIONS.md` (the X(−t) erratum).
- UST: `~/directed-distance-ust/DirectedUST/Infrastructure/LimitTheory/HeavyTail/*`, `DirectedUST/Frozen/Probability/*`.

Deliver `review/plans/fclt-design.md` with:
1. **Exact statement candidates** for `thm_1_6_ldp` and `thm_1_6_sdp`: the space (DLQG1's whole-line càdlàg
   space, or a new one), the scaling law as a `ProbabilityMeasure`, the limit (glued product of the two half laws),
   and the half-law predicates. The predicates are: a d_L/2-stable subordinator (negated) or a spectrally positive
   d_S/2-stable process, and a d/2-stable Lévy process with skewness −sk, each strictly stable, given by the
   exact characteristic exponent with the paper's skewness convention (footnote 8). Include the negative-time
   convention (default: DLQG1's right-continuous reversal) and the paper's statement strength (default: ∃ scales).
   Write them in `.lake/probes/fclt/*.lean` with `sorry` and check they elaborate
   (`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; lake env lean .lake/probes/fclt/<File>.lean`). Copy the
   elaborated text into the doc. Use `module` headers. Each new predicate needs a non-vacuity plan: show the
   predicate is satisfiable, e.g. by the limit law itself.
2. **Route**: which DLQG1 generic modules to import (verify they are generic, not triangulation-specific, and run
   `python3 -I tools/closure/clos.py <Module>` for each, policy AUTO-1). Which UST pieces to vendor (closure must
   avoid UST `Frozen.*`). What must be built: tail asymptotics → characteristic-function expansion for general α
   and skewness, the subordinator case α < 1, the two-sided skewed left half, independence of the halves from
   Prop 1.7(i), and the reduction from X to i.i.d. sums. For each piece, give the exact Lean statement and size.
3. **Packet list**: bounded Sonnet packets (≤ about 1,500 lines each), owned files under
   `BipolarUniversality/Infrastructure/StableFCLT/` and `BipolarUniversality/Internal/Thm16/`, dependencies,
   sizes, risks and order. Mark any Fable candidate.
4. **Numerics** (optional): `tools/ref/fclt_*.py` checks of the skewness and constants bookkeeping, e.g. the
   Lévy measure from (1.15)–(1.17)/(1.19)–(1.21) and the characteristic exponent with the paper's sign.
5. **Risks and open questions** (for the author packet: list exactly what the author must rule on).

Hard rules: write only `review/plans/fclt-design.md`, `tools/ref/fclt_*.py`, and probes under `.lake/probes/fclt/`
(delete the probes at the end, after copying their elaborated text into the doc). Never edit anything else, never
edit `.lake/packages/`, no `lake build` of whole projects, no `lake clean`, no commits, no subagents. Use the full
budget and write the doc incrementally.
