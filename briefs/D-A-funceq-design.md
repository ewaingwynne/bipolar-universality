# Brief D-A — design spike: the map side of §4 (Props 4.5, 4.6, Cor 4.8, Prop 4.3) on the bipolar-busemann API

Goal: a reviewed, Lean-level design for proving the functional equation (Prop 4.3, (4.5)/(4.6) as displayed in the
PDF, with complex-conjugate bars) from the frozen and internal API of the dependency `bipolarbusemann`. The output
is a design document plus probed Lean interface stubs. No production Lean code.

Read first:
- `CLAUDE.md`, `PLAN.md` §§5–6, `ERRATA.md`.
- `review/source-audit/S1.md` (findings G4–G6 on Prop 4.6 locality, P8 on (4.18), T1 on overlines, the
  Monte Carlo §3.3) and `review/M0-survey-busemann-api.md`.
- Paper §4: `source/universality.pdf` pp. 26–38 (`paper.txt` L1553–2373). Figure 5 is central.
- bipolar-busemann designs that solved similar problems: `~/bipolar-busemann/review/plans/maps-side-design.md`
  (cut/glue, Lemma 2.19), `prop41-design.md`, `chain47-interface.md`, `rest-interface.md`, `rigid-interface.md`,
  and `review/FINAL-REPORT.md` (lessons: prefer reachability arguments to face/Jordan arguments; never route through
  `sliceG` on quadrant walks; probed interfaces plus finite oracles before hard packets).
- Lean sources under `.lake/packages/bipolarbusemann/BipolarBusemann/` (Frozen and Internal: `xk`, `yVtx`,
  `zVtx`, `leftPathHalf`, `qSideMap`, `hatMap`, `tauK`, `lemma45`, `prop_3_7`, `prop_4_1`, `lemma_2_19_*`,
  `busLim*`, `qb_xdp_add`, `qb_admissible`, the HalfPlane quiver instances).

Deliver `review/plans/funceq-design.md` with:
1. **Mathematical route**, step by step, at Lean granularity. Cover the stopping time τ and the events E^k_ij on
   `W.lawZ`, Prop 4.5 (time-space reversal), the decomposition M_I…M_V, the localization of the three increments
   (S1 G4/G5: the non-crossing with P_{y_J}, and XDP distances inside a submap equal to those in M_{0,∞}), the
   conditional independence and laws in Prop 4.6, Cor 4.8, and the first-step analysis that combines the cases
   into (4.5)/(4.6) (S1 P8: use X(1)−Y(1) = XDP(x₁,w) − XDP(y₁,w)). For each step: which existing Busemann theorem
   it consumes (exact name and file), or what must be proved (with a size estimate in lines).
2. **Lean interface**: exact statements of the new definitions (τ, E^k_ij, the submaps or their σ-algebra
   generators, G, H as integrals over `W.lawZ` of a measurable version X/Y) and of every intermediate lemma. Write
   them as stubs with `sorry` in `.lake/probes/funceq/*.lean` (untracked; never under `BipolarUniversality/`).
   They must elaborate against the real dependency modules: run
   `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; lake env lean .lake/probes/funceq/<File>.lean`.
   Copy the elaborated stubs verbatim into the design doc. Use `module` headers like the project's files.
3. **Finite oracles**: for every claimed combinatorial or geometric fact that a worker would otherwise discover
   to be false (locality of geodesics, which submap carries which increment, the equality of distances inside
   the submaps), a Python check in `tools/ref/funceq_*.py` using the existing reference models
   (`~/bipolar-busemann/tools/ref/kmsw.py`, `geodesic.py`; `tools/ref/prop43_mc.py`). Record the commands and outputs.
4. **Packet list**: bounded worker packets (target, owned files, inputs, size, risk, order), at most about
   1,500 lines of Lean each, marking which packets are Fable candidates.
5. **Risks and open questions** for the orchestrator.

Hard rules: write only `review/plans/funceq-design.md`, `tools/ref/funceq_*.py`, and probe files under
`.lake/probes/funceq/` (delete the probes at the end, after copying their elaborated text into the doc). Never edit
anything else, never edit `.lake/packages/`, no `lake build` of whole projects, no `lake clean`, no commits, no
subagents. Use the full budget and write the doc incrementally. If an exact API is insufficient, say so precisely
(name, what is missing) instead of working around it.
