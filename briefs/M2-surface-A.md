# Brief M2-A — statement surface draft, part A (everything except §7/§8)

Goal: one coherent, elaborating probe tree `.lake/probes/surface/` containing the exact candidate frozen
declarations (definitions and theorem anchors with `sorry` bodies) for all results of the paper except §7/§8
(those come from design D-D, part B). Plus a report `review/approvals/M2-surface-A.md` that lists every declaration
with its source locator and the reasons for each modeling choice. This is the text the author will approve, so
fidelity to the PDF is the only criterion. No production code.

Read first: `CLAUDE.md`, `PLAN.md` §5, `ERRATA.md` (all AUTO entries and errata), `review/approvals/next-packet-pending.md`,
source audits `review/source-audit/S1.md` … `S3.md` (sections "Lean-relevant conventions" and "Proposed anchor
list"), `review/M0-survey-busemann-api.md`, and the designs `review/plans/funceq-design.md` (§8 adjudication) plus
`funceq-design-review.md` (its proposed Prop 4.6 / Cor 4.8 / Prop 4.3 texts), `harmonic-design.md` §1.3 (Prop 5.7),
`fclt-design.md` §1 (Thm 1.6 and helper definitions). Paper: `source/universality.pdf` (authoritative).
Existing project code you may import: `BipolarUniversality/Internal/Params/{Rho,Gamma}.lean`,
`BipolarUniversality/Infrastructure/Harmonic/*`. Dependency `.lake/packages/bipolarbusemann` (Frozen surface: reuse,
never redefine).

Layout of the probe tree (mirrors the future `BipolarUniversality/Frozen/`): one declaration per file;
`Defs/<Name>.lean` for definitions, `Anchors/<name>.lean` for theorems. Every file is a `module` with
`public import`s, a module docstring citing `paper.txt:Lx-Ly` and the PDF page, `@[expose] public section`,
`namespace BipolarUniversality`. Anchors may import Defs files and dependency modules, never Internal files (the
frozen surface may not depend on implementation; if a definition genuinely needs a lemma, say so in the report).

Declarations to draft (names are suggestions; keep them Mathlib-style):
1. **Definitions**: `rhoOfGamma`, `gammaOf (W : Weights)` (inverse of (1.10)), `dL`, `dS`, `skL`, `skS` (1.13); the
   characteristic functions G, H of (4.1)/(4.2) and the Laplace transforms Ψ, Φ of (2.1)/(2.5), each defined from
   a measurable Busemann version X / Y as integrals over `W.lawZ`. Decide whether they take the version as an
   argument (then add the a.s.-uniqueness fact as a graph node) or use the law; justify. τ (4.7) and E^k_ij (4.8);
   the stable-law predicates and scaling path of Thm 1.6 (from fclt-design.md); the half-disk sets of Prop 5.7 (or
   import them from Infrastructure/Harmonic if they are `@[expose]` and source-faithful; explain).
2. **Re-export anchors** (sealed at once later, AUTO): Prop 1.5 (= `thm_1_6` of the dependency), Prop 1.7 (i)–(iv),
   Prop 4.2 (i)–(v), the Y₋₁ statements, Prop 4.7 (prop_3_7 plus the internal `lemma45`), in this paper's wording.
3. **New anchors**:
   - Thm 1.6 LDP and SDP.
   - Thm 1.9: (va) one anchor `∃ c_L > 0` with (1.14)–(1.16) and (1.17); (vb) one anchor with (1.18)–(1.21); a
     separate centered anchor (AUTO-7).
   - Props 2.1 and 2.3, each one anchor with the shared constant.
   - Lemma 3.5 (two conjuncts: bijection with step subset J, and the law (3.5)).
   - Prop 4.3 LDP and SDP, as displayed in the PDF (conjugate bars; on t ∈ (−r, r) with ∃ r > 0).
   - Prop 4.5, Prop 4.6, Cor 4.8.
   - Prop 5.7 (a) and (b) (copy §1.3 of harmonic-design.md exactly).
   - Non-vacuity: a `Weights` instance for the triangulation (ω₁,₂ = ω₂,₁ = 1), with ρ = −1/2 and γ = √(4/3); and
     §1.4 examples (ruling R1, low priority): for each of the seven families, an anchor stating that the weights
     satisfy (1.3)–(1.5) (i.e. a `Weights` structure exists with that ω) and give the stated ν, ρ and γ. Use
     `tools/ref/examples.py` and S1 §3.1 for the exact claims, and check them against the PDF pp. 12–15.
4. Every quantifier and constant scope exactly as in the PDF. Each `∃ r₀`/"after shrinking" per AUTO-4. A.s. scopes
   on `W.lawZ`.

Checks: elaborate every probe file
(`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; lake env lean .lake/probes/surface/<path>.lean`, compiling
imported probe files first with `lake env lean -o` if needed, or put shared Defs in one probe module tree and build
it with a scratch lakefile-free approach: `lake env lean` each file in dependency order). Only `sorry` warnings
are allowed. Then run a joint elaboration of all anchors.

Report `review/approvals/M2-surface-A.md`: for each declaration, give the full Lean text (copied from the
elaborated probe), the source locator, a one-paragraph faithfulness note (binders, quantifier order, carriers,
deviations and which AUTO/ruling/pending-packet item justifies each), and open questions. Mark which items are
re-exports (AUTO) versus need author approval.

Hard rules: write only `.lake/probes/surface/**` and `review/approvals/M2-surface-A.md`. Do NOT delete the probe
tree at the end (the orchestrator freezes from it; it stays untracked under `.lake/`). Never edit anything else or
`.lake/packages/`; no `lake build` of the whole project; no `lake clean`; no commits; no subagents. Obey
`briefs/_hard_rules.md` for any Lean you write. Another worker is concurrently writing
`review/plans/section7-design.md` and `.lake/probes/s7/` — do not touch those. Use the full budget and write the
report incrementally.
