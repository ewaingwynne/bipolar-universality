# Brief D-D — design spike: §7 (Cors 1.11–1.13, Lemma 7.1, Def 7.2, Cor 7.3, Lemmas 7.4–7.8) and §8 (Prop 1.14)

Goal: a Lean-level design for porting [BG25] §7 (as formalized for triangulations in DLQG1) to general faces on the
bipolar-busemann API, plus §8. Deliver exact statement candidates for the §7/§8 anchors, a route per lemma, and a
packet list. No production Lean code.

Read first:
- `CLAUDE.md`, `PLAN.md` §§5–6, `ERRATA.md` (E-1..E-4, AUTO-8/9), `review/approvals/next-packet-pending.md`
  (Cor 1.13 boundary reading).
- `review/source-audit/S4.md`: the whole report, especially §8, the DLQG1 correspondence and porting estimate
  (13–20k lines), the live-vertex issue P5, G5/G7/G9/G15, Q2–Q6.
- `review/M0-survey-busemann-api.md` (Lemma 2.18, renewal U bounds `add_one_div_mean_le_renewalU` and
  `renewalU_le`, ladder times, the mirror/dual toolkit, Brownian/Donsker).
- Paper: `source/universality.pdf` pp. 10–11, 15 (statements), §7 pp. 72–78, §8 pp. 78–81, App. B p. 88. [BG25] v2
  §7: `source/secondary/bg25-arxiv-2510.26123v2/tex/finite.tex`.
- DLQG1 §7: `.lake/packages/DirectedDistances/DirectedDistances/Paper/Section7/`, `PaperProofs/Section7*`,
  `Paper/Section1/{BoltzmannLDP,CellLDP,CellSDP,BoltzmannLawDefinition}.lean`, `~/ext-src/dlqg1/CORRESPONDENCE.md`,
  `docs/ERRATA-AND-DEVIATIONS.md`.

Deliver `review/plans/section7-design.md` with:
1. **Exact statement candidates** (as Lean, elaborated in `.lake/probes/s7/*.lean` with `sorry` bodies:
   `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; lake env lean .lake/probes/s7/<File>.lean`; copy the
   elaborated text into the doc; `module` headers) for:
   - Def 1.10 (left-tilted law on finite bipolar maps with right boundary r, as a measure on the Busemann
     map-class space) with its well-definedness (finite mass, Lemma 7.1 (7.4)).
   - Cor 1.11 (four sub-statements as in S4).
   - The cell M_{0,n} and its boundaries.
   - Cor 1.12, Cor 1.13 (three bullets).
   - Lemma 7.1, Def 7.2, Cor 7.3.
   - §8: weights Ω⁰ (a = b only, (1.3)–(1.4), no (1.5)), ν⁰, M⁰_{0,n}, diam_L/diam_S, Prop 1.14 (convergence in
     distribution to σ_{L⁰} sup_t (B_t − inf_{s≤t} B_s), with the Brownian motion from the Busemann/UST library).
   Use the Busemann carriers (`Weights`, `Step`, `lawZ`, `runSteps`, `stageN`, KState boundaries, `Mnlr`, `MAll`,
   XDP distances); reuse, never redefine. For Ω⁰, decide how to obtain a step law without `Weights` (a new
   structure `DiagWeights` plus its ν⁰, or a generic step-law parameter), and check which Busemann definitions
   need `W : Weights`.
2. **Route** per result: which DLQG1 Section7 lemma is the template (file and name); what changes (live-vertex
   indexing, renewal U instead of explicit triangulation formulas, second-moment bound instead of Hoeffding, the
   orientation-reversal encoding with dual weights for Cor 1.13, the stable-limit property for Lemma 7.6 (G7));
   which Busemann theorem or new infrastructure supplies each input; which inputs come from Thm 1.6/1.9 (anchors
   of other fronts — state the exact form needed, so the frozen statements of Thm 1.6/1.9 serve §7).
3. **Packet list**: bounded Sonnet packets (≤ about 1,500 lines each), owned files under
   `BipolarUniversality/Internal/Section7/`, `Internal/Section8/` (and `Infrastructure/` for generic pieces),
   dependencies, sizes, risks and order. Mark Fable candidates (e.g. the planar separation lemma in Lemma 7.8, G15).
4. **Risks and open questions**, including anything for the author packet.

Hard rules: write only `review/plans/section7-design.md`, `tools/ref/s7_*.py` (optional), and probes under
`.lake/probes/s7/` (delete the probes at the end, after copying their elaborated text into the doc). Never edit
anything else, never edit `.lake/packages/`, no `lake build` of whole projects, no `lake clean`, no commits, no
subagents. Use the full budget and write the doc incrementally.
