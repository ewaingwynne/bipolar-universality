# STATUS

## 2026-12-17 · arXiv v1

The formalization targets [arXiv:2612.18916v1](https://arxiv.org/abs/2612.18916v1).
The [comparison](review/source-audit/arxiv-v1.md) covers the 15 changed pages. All 48 theorem
anchors and 54 definitions remain sealed. The manifest now cites the v1 transcript.
See [RESULTS.md](RESULTS.md) for the correspondence and [ERRATA.md](ERRATA.md) for AUTO-19.

## Original project ledger

Phase: **M0 (setup) started 2026-12-07.** Plan accepted (R1–R3 in ERRATA.md).

```text
DRAFT_ANCHORS: 0
UNREGISTERED_SORRIES: 0
DRAFT_IMPORT_VIOLATIONS: 0
SEALED_THIS_TURN: 0
```

Done: repository created; sources pinned (`source/SHA256SUMS`); Lake dependency on bipolar-busemann
@ `ca90e81` wired and smoke-tested (no recompilation).
M0 done: tools adapted, gate passes; surveys `review/M0-survey-busemann-api.md`, `review/M0-survey-analysis.md`.
M1 in progress: source audits S1–S4 done (F 0/0/0/2, the two F are proof-level errata E-1/E-2; G 16/15/14/17).
Design spikes: D-A (functional equation, map side) and D-B (harmonic toolkit) running; queued: D-C (Thm 1.6
FCLT), D-D (§7 port from DLQG1, est. 13–20k lines), §8. Author items queue: `review/approvals/next-packet-pending.md`.

## 2026-12-07 update
- M2 done: author packet M1-M2 approved (ERRATA R4); 102 declarations frozen (54 defs, 48 theorem anchors), manifest written,
  16 anchors SEALED (re-exports Props 1.5, 1.7, 4.2, 4.7; Prop 5.7 a/b), 32 DRAFT_SORRY. Tag `surface-v1` (8a87e41).
- Infrastructure landed: Harmonic (Prop 5.7), Params (ρ, γ), CharFun (Appendix A, Lemmas 5.1/6.1 abstract), StableFCLT P1.
- In progress: StableFCLT P2 (Abelian lemma); M3 graph slice A extraction.
- Later 2026-12-07: StableFCLT P2/P3/P4/P6 + P10 (real k) landed (`halfLine_fclt_stable`, `wholeLine_fclt_stable`,
  `wholeLine_fclt_stable_busemannScalingPath`; 9bfccf0). M3: slices A–E extracted and merged (663 nodes), structural lint clean
  (296b7b8); fresh slice reviews running (A first), then global review. In progress: StableFCLT P5 (Gamma phase).
- 2026-12-07 (cont.): M3 DONE — dependency graph reviewed (5 slice reviews + 4-part global review), all lint gates pass,
  tag `depgraph-v1` (675 nodes, 780 coverage items). Proved: StableFCLT P5 (Gamma phase); Thm 1.6 conditional on the
  Thm 1.9 conclusions (seal = one `exact`); Prop 4.5 SEALED; Route X P0 (stage at τ), P2 (locality), P3 (entry formula).
  ERRATA AUTO-15 (Remark 2.2 coverage), AUTO-16 (skip-free route for Cor 1.13). Running: Route X P4, §8 Lemmas 8.1/8.2.
- 2026-12-07 (cont.): sealed Lemmas 8.1, 8.2, Prop 1.14, Lemma 3.5, the seven §1.4 examples (29/48 theorem anchors sealed).
- 2026-12-07 (cont.): sealed Lemma 7.1 (integrability) and Defs 1.10 / 7.2 (well-definedness, probability) via `Internal/Sec7Base/` (33/48 theorem anchors sealed).
  Route X P4 (B, C, A identification) and P6 (law of A, walk-level independence of E and Zhat; no planar decoder) landed.
- 2026-12-07 (cont.): sealed Prop 4.6 and Cor 4.8 (Route X P5+P9; 35/48 theorem anchors sealed).
- 2026-12-08: §5 analytic chain landed (`Internal/Sec5/`, 2.4k lines): `prop_2_1_of_funceq_lemma53` (Prop 2.1 from the Prop 4.3 LDP conclusion and the Lemma 5.3 bound; seal = one `exact`). Route X P7 prefix (first-step zero cases) landed.
- 2026-12-08: sealed Prop 4.3 LDP and SDP (Route X P7+P8; Route X complete; 37/48 theorem anchors sealed).
- 2026-12-08: Lemma 5.3 walk side landed (`Internal/Lemma53/`, `Infrastructure/WalkTail/`): Step 0 reduction, persistence bound P(τ > n) ≤ C/√n proved in-project, Kolmogorov maximal inequality; `lemma_5_3_bound_of_domination` (remaining input: planar domination −X(1) ≤ #E₀,₁ ≤ τ′₋ + UR₋ under the mirror law).
- 2026-12-08: Lemma 5.3 reduced to one planar statement (`APathBound`, via busemann's mirror coupling `Psi` + time reversal; `lemma_5_3_bound_of_aPathBound`). Two Sonnet attempts stalled on the window lemma; escalated to Fable (brief L53c).
- 2026-12-08: §6 analytic chain landed (`Internal/Sec6/`, `Infrastructure/Sec6Aux/`, 2k lines): `prop_2_3_of_zero_means` (Prop 2.3 from the zero means of Lemma 6.3; binders and conclusion verbatim, plus four explicit integrability/mean hypotheses).
- 2026-12-08: Lemma 5.3 proved (Fable, `Internal/Lemma53/`: the window bound gives path length ≤ τ′, so UR is not needed); sealed Prop 2.1 (38/48 theorem anchors sealed).
- 2026-12-08: Lemma 6.3 proved (map side via busemann cut vertices, SLLN on truncations, ratio argument); sealed Prop 2.3 (39/48 theorem anchors sealed).
- 2026-12-08: sealed Thm 1.9 (va) (Lemma 5.9 via DLQG1 Karamata, AUTO-17) and Thm 1.6 LDP (conditional helper + `thm_1_9_va`) (41/48 theorem anchors sealed).
- 2026-12-08: sealed Thm 1.9 (vb), Thm 1.9 (vb, centered) (Lemmas 6.11, 6.12) and Thm 1.6 SDP (44/48 theorem anchors sealed; only §7 Cors 1.11, 1.12, 1.13, 7.3 remain).
- 2026-12-08: §7 wave 1 landed (cell embeddings + distance monotonicity, boundary lists/lengths, ladder/hitting tails, tightness, maximal bounds); literal "all cell vertices reachable from x₀" is false, replaced in S7-Z2.
- 2026-12-08: §7 wave 2 landed: cell reachability (unreachable pairs: ldp = ⊥, sdp = ⊤; Cor 1.12 upper bound unaffected, Cor 1.13 bullets get explicit live reachable witnesses — no change to frozen statements needed), live-vertex index + merge-time identities (7.14)/(7.27), LL/LR boundary times. Open: G12 (η_r = Ŝ_{τ̂_r^R}), UL/UR times.
- 2026-12-08: §7 S7-D landed: long-path lemma (first exit through the upper boundary; no coalescence) and `cellLdpLower` (lower half of Cor 1.12, frozen left conjunct verbatim).
- 2026-12-08: §7 S7-R landed (revDual: `RevIso`, distance swap, boundary swap, `W.lawN.map revSeq = W.dual.lawN`; revRefl open, needed for Lemma 7.8).
- 2026-12-08: sealed Cor 1.12 (boundary dictionaries, core Busemann inequality on M_{0,∞} and M_{n,∞} with a common target, `cellLdpUpper`; 45/48 theorem anchors sealed).
- 2026-12-08: sealed Cor 1.13 (46/48 theorem anchors sealed).
  Landed S7-G2: boundary dictionary (`ae_sdpDict`), `cellSdpUpper1`; **cor_1_13 SEALED**. Landed S7-L567 (d9655d0): `lemma_7_4_edges`, `lemma_7_5`, `lemma_7_7` (7.6 not started). S7-L6 analysis: naive coupling route fails (long path starts at x_{-l}). Landed (8e0651c): planar separation `planarSep_path`/`planarSep_dist_le` (S7-P, induction on KMSW steps, Sonnet); Lemma 7.6 pieces `hat_reach_sink`, `cellLdpLowerFrom`, `lawN_restart_ge` (S7-L6b). Landed S7-L6c (3984090): `hat_lift_path` (out-closure lift), `shift_cell_ldp_le`. Landed S7-L6d: `ul_record_endId`. Landed: `hat_ldp_lower_det` (S7-L6e, deterministic core of 7.6; hypothesis hZh = record vertex in the current block), `revReflClass`/`revRefl_ul_dist`/`ulDist_eq_of_KReps` (S7-RR, 60201b1). **Lemma 7.6 PROVED** (79882a5, Fable: hat-walk restart at a deterministic time + `Phat_toReal_le`). Landed S7-L8a (600a1f3): `hat_sdp_step1` (future-tail witness; ERRATA AUTO-18). **Lemma 7.8 PROVED** (7a5c0b2: `U_nat_le_add`, `tsum_bad_le`, `lemma_7_8_of_step1`, `lemma_7_8`). Running: Cor 7.3 + Cor 1.11 assembly (brief S7-M, Sonnet); Landed S7-G (ade7036): exit decomposition, `sdpExit_core_of_dict`, `cellSdpUpper1_of_dict`, `cor_1_13_of_cellSdpUpper1` (conditional on the dictionary). Landed S7-B: `lemma_7_4_law` ((7.7), law of the marked hat pair = `uTiltedLaw`; by-product `uTiltedTotal W r = 1`). Landed S7-F: `cellSdpLower` (bullet 3), `bullet2_of_bullet1_dual` + `gammaOf_dual`. Landed: S7-C1 (sup-tightness, maximal-inequality route) and S7-C2 (SDP regularity via exponential martingale). §7 plan: section7-design.md §4.1 (~16k lines, waves 1–6).
- 2026-12-08: sealed Cor 7.3 and Cor 1.11 (48/48 theorem anchors sealed; all 102 manifest entries SEALED). Lemma 7.6 by hat-walk restart (Fable), Lemma 7.8 by future-tail Step 1 + reversal/reflection mass bound + planar separation; Cor 1.11 from Cor 7.3 with factor K = c_U⁻¹ (sharper than M²). Next: M11 closure (graph LEAN_STATUS, statement audit, clean rebuild, tag).
- 2026-12-08: M11 CLOSURE. Post-seal audits AU-S7, AU-S45, AU-S68, AU-RE: all 48 theorem anchors PROVED (EXCESS 0). RESULTS.md final. Clean in-place rebuild (rm -rf .lake/build; lake build: 22072 jobs, 2m20s), full tools/check.sh PASS, check_results 48/48 standard axioms, verify-abi OK (102 anchors). Tags all-sealed, verified-full-build. PROJECT COMPLETE.
