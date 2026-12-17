# ERRATA, rulings and AUTO decisions

Rulings (`R-n`) are author decisions. `AUTO-n` are orchestrator decisions under the approval policy
(PLAN.md §10), vetoable retroactively. `E-n` are paper errata (confirmed by a source audit).

## Status in [arXiv:2612.18916v1](https://arxiv.org/abs/2612.18916v1)

The dated rulings and audit findings below record the **7 December draft**. Version 1 resolves
E-1 (the initial edge in (8.2)), E-2 (the running infimum in the proof of Proposition 1.14)
and E-3 (the reference in Table 1). E-4 remains a limitation of PDF text extraction.
The [v1 comparison](review/source-audit/arxiv-v1.md) records the remaining readings of (8.1)
and the conditional mark law on p. 78.

- **AUTO-19 (2026-12-17, source update).** The authors’ arXiv v1 PDF now controls under R3.
  As in AUTO-14, the manifest update is confined to the source metadata. The endpoint in Corollary
  1.13 is explicit in v1 and agrees with R4 P2. The proofs retain AUTO-18. No change to any
  approved declaration, proof, contract, approval record or ABI was needed.

## Rulings

- **R0 (2026-12-07, author's launch instructions).** Formalize all results of the paper; Lean must
  compile with no `sorry`. At most two Sonnet subagents at a time; audits by Sonnet; Fable only for
  especially hard code. Follow the lean-orchestrator and build-proof-dependency-graph skills. Results of
  the DLQG1 formalization of [BG25] and of the bipolar-busemann formalization of [BGW26a] may be reused.
  Deliverable: private repo `github.com/ewaingwynne/bipolar-universality`. Minimize approval requests:
  batch them and auto-approve obvious decisions.

- **R1 (2026-12-07, Q1).** §1.4 examples are IN SCOPE as a low-priority final batch: for each of the
  seven weight families, the weights satisfy (1.3)–(1.5) and give the stated ν, ρ, γ (the [BGSP26]
  forward references stay out).
- **R2 (2026-12-07, Q2).** Default exclusions accepted: Conjectures 1.15–1.17 and §1.6, Remarks 1.8, 4.4,
  4.9, 6.4 (unless a proof uses it), 8.3, footnotes, and the edge-count remark after Cor 1.11 (L594–599).
  Remarks 2.2, 2.4 and 3.4 stay in as graph nodes.
- **R3 (2026-12-07, Q3).** PDF only; no TeX source.
- **Defaults (no veto):** reuse of the bipolar-busemann surface and sealed results through the Lake
  dependency; no externals; approval policy of PLAN.md §10.
- **R4 (2026-12-07, packet M1-M2, `review/approvals/M1-M2.md`).** All defaults accepted. P1: Thm 1.6 conventions
  (right-continuous reversal for negative times, whole-line càdlàg space with local J₁, stable laws via the
  characteristic exponent with footnote-8 skewness, ∃ scales). P2: §7/§8 modeling (`StageVtx`, Def 3.2 boundary reading
  with x₁ included in "right of λ₀", `DiagWeights`, Prop 1.14 form). P3: freeze every new anchor exactly as in
  `review/approvals/M2-surface-A.md` and `M2-surface-B.md` (probe trees `.lake/probes/surface{,B}/`), plus
  `def_7_2_prob` (AUTO companion).
- **AUTO-13 (2026-12-07, M2).** Re-export anchors (Props 1.5, 1.7, 4.2, 4.7) and Prop 5.7 (a)/(b) are sealed at freeze
  with `by exact` providers; the Lemma 5.1/6.1 infrastructure (`Infrastructure/CharFun`) is stated for an abstract pmf
  on ℤ × ℤ, with the `Weights.nu` wrapper left to the §5/§6 packets.
- **AUTO-14 (2026-12-07, M3).** Metadata correction: `frozen-anchor-manifest.json` recorded `source.revision` as the companion
  paper's transcript hash (a stale constant in `tools/manifest_add.py`). All 102 entries now carry this paper's
  `paper.txt sha256:692e4fe4…4a52d49`; no file, statement, ABI or hash of a Lean file changed (checker passes).

## AUTO decisions

- **AUTO-1 (2026-12-07, M0).** DLQG1 import policy relaxed versus bipolar-busemann: any *generic* (not
  triangulation-specific) DLQG1 module may be imported after a `tools/closure/clos.py` check, whatever its
  closure size, if it is listed in `Infrastructure/DLQG1Imports.lean` and the joint-import gate passes. Reason
  (survey S-B): every useful DLQG1 analysis module (Tauberian chain 31–38 modules, skewed-stable fdd and window
  tightness 25–66) exceeds the old cap of 10, and all of them are already built with identical pins, so the
  cost is only name-clash risk, which the gate checks. Copying a small lemma stays preferred when it avoids a
  large closure.
- **AUTO-2 (2026-12-07, M1, S2 Q2).** Prop 5.7 is frozen as two anchors in `Frozen/Anchors/` (it is a
  numbered result): (a) continuous extension to 0 under (i)–(iii); (b) the gradient bound under (i)–(iv). It
  is a conjunct split with no shared witness. Both are statements about an arbitrary real function on the
  half-disk, with no source objects.
- **AUTO-3 (2026-12-07, M1, S2 G14/P6).** Lemma 5.9 (and by analogy Lemma 6.11) is routed through DLQG1's
  Laplace-form chain (`tendsto_tail_laplace_of_pgf_defect`, `tendsto_tail_power_of_boundary_expansion`), not
  through `real_tauberian_below_one` (a characteristic-function statement with different boundary data). The
  graph node keeps the paper's statement; only integer-valued Z is used.
- **AUTO-4 (2026-12-07, M1, S2 P2–P4).** "After possibly shrinking r₀" is formalized as `∃ r₀ > 0` in every
  affected node, with r₀ shrunk explicitly along the chain Prop 5.2 → Lemma 5.4 → Props 5.5/5.6 (and its §6
  analogue).
- **AUTO-5 (2026-12-07, M1, S3 Q1).** Cited classical tools that the paper applies only in a special case (the
  Tauberian Lemmas 5.9 and 6.11, applied to ℕ-valued X + 1) are formalized as graph nodes in the generality
  used (ℕ-valued), with a recorded deviation in RESULTS.md. They are not paper results and not anchors.
- **AUTO-6 (2026-12-07, M1, S3 Q2).** §6.2 re-route: the explicit branch L_ε = 2 Log z + Log(ε/z²) (n = 0, m = 2)
  replaces the abstract-logarithm construction. The graph gets a route node; Prop 2.3 and Thm 1.9 are unchanged.
  The re-route keeps the statements.
- **AUTO-7 (2026-12-07, M1, S3 Q3).** Thm 1.9 (vb) is split into `∃ c_S > 0` with (1.18)–(1.20) and (1.21)
  substituted, plus a separate anchor for "E[X(0)−X(−1)] = E[X(1)−X(0)] = 0". There is no shared witness
  between the two. (va) is one anchor `∃ c_L > 0` with (1.14)–(1.16) and (1.17).
- **AUTO-8 (2026-12-07, M1).** Errata E-1 and E-2 are local proof-level fixes with a unique repair; the proofs
  follow the corrected formulas.
- **AUTO-9 (2026-12-07, M1, S4 Q2).** "With probability tending to 1 as A → ∞, uniformly in r (or n)" is
  formalized as `∀ ε > 0, ∃ A, ∀ r, P(…) ≥ 1 − ε` (no rate).
- **AUTO-10 (2026-12-07, M1, D-A).** §4 map side follows Route X (entry-vertex formula) instead of the paper's
  M_I…M_V submap route. It is a re-route keeping Props 4.3, 4.5, 4.6 and Cor 4.8 as stated; the design was
  reviewed by a fresh agent (`review/plans/funceq-design-review.md`, ACCEPT-WITH-CHANGES, all findings adopted
  in `funceq-design.md` §8).
- **AUTO-11 (2026-12-07, M1, D-C).** The Thm 1.6 route imports 17 generic DLQG1 `Probability.*` modules (union
  closure 63 modules, disjoint from the old allowed set, joint import clean) under AUTO-1, and vendors 12
  exponent-free UST HeavyTail files. The list and closure sizes are in `review/plans/fclt-design.md` §3.
- **AUTO-12 (2026-12-07, M1, D-D).** Cors 1.11, 1.13 and 7.3 are joint statements (one C per δ for all bullets),
  the literal reading. Cor 1.11 bullet 3 is quantified over every representative. Lemmas 7.4–7.8 are graph nodes,
  not anchors.

## Findings on the December 7 draft

Confirmed by the M1 source audits (`review/source-audit/S1..S4.md`; T/P items are listed there and are applied
silently in the formal statements; the items below change a displayed formula):

- **E-1 (S4 F1, Lemma 8.2, paper.txt:L5080–5110).** (8.2) and "the upper-left boundary has length exactly
  L⁰(n+1) − min L⁰" are off by one: by [BGW26a, Lemma 2.7(1)] the length is L⁰(n+1) − min_{[0,n+1]} L⁰ + 1, which
  is what the stated diam = 1 + D_n needs. Checked exhaustively (132,638 step words). The statement of Lemma 8.2
  is unaffected.
- **E-2 (S4 F2, proof of Prop 1.14, paper.txt:L5186–5190).** The functional must be f ↦ sup_t (f(t) − inf_{s≤t} f(s))
  (maximal drawup), not inf over s ∈ [0,1] (that is the range). (1.26) is stated correctly.
- **E-3 (S4 P5/Q3 and Appendix B).** Table 1's row "[BG25, Lemma 3.10] ↔ [BGW26a, Lemma 2.12]" should point to
  [BGW26a, Lemma 2.13] (2.12 is a Remark). The [BG25] §7 index identities assume every boundary vertex has an
  outgoing edge; here x_k enumerates only the live ones, so the ported proofs use the live-vertex indexing.
- **E-4 (S1 T1, S2, S3).** paper.txt drops complex-conjugate bars in (2.8), (4.5), (4.6), (4.15) and throughout §6;
  the PDF is correct. (This is a transcript artifact, not a paper error; recorded so that no one "fixes" it.)
- **AUTO-15 (2026-12-07, M3).** Ruling R2 keeps Remarks 2.2, 2.4 and 3.4 in the dependency graph. Remark 2.4 is a node
  (consumed in the proof of Thm 1.9(vb), L4434). Remark 2.2 is consumed nowhere, and a node feeding no frozen root violates
  the graph invariant, so its coverage item is disposed to `thm:1.9.va#eq1.14`, whose conclusion is exactly the relation
  c_L = c_ell/Gamma(1-d_L/2) (L3381). Follows R2; no statement changes.
- **AUTO-16 (2026-12-07, M3).** Cor 1.13 bullet 3, SDP lower bound: the BG25 Lemma 7.6 regularity input (7.21) ("a
  spectrally positive stable process does not stay positive on any interval") may be proved by a discrete substitute — a
  skip-free downward first-passage argument for the walk with the heavy tails of Thm 1.9(vb) (source audit S4 §2.2 item 2,
  gap G7) — beside the paper's continuum route. A re-route that keeps the statement; graph node `cor:1.13#route-skipfree`.
  (Earlier graph notes mislabelled this as "S4 T5" / "AUTO-10".)
- **AUTO-17 (2026-12-08).** DLQG1's compiled Tauberian modules `DirectedDistances.Tauberian.*` (those with a built
  olean in the dependency; closures DLQG1-only per `tools/closure/clos.py`, e.g. `TauberianPower` 31 modules) and
  `DirectedDistances.PaperProofs.AppendixA.TauberianAboveOne` are added to the allowed DLQG1 imports, for Lemmas 5.9
  and 6.11. Unbuilt DLQG1 modules stay forbidden (building them would write into `.lake/packages/`).
- **AUTO-18 (2026-12-08), note for the author, no statement change.** Lemma 7.8 Step 1 ("P must intersect J_r by
  planarity", via [BG25, Lemma 7.13 Step 1]) needs the endpoint of the short path P to be a vertex of the upper
  boundary of M_{0,n} that is the tail of a *future* edge. The statement of Cor 1.13 bullet 1 only gives a vertex of
  UL ∪ UR, and such a vertex can be the junction vertex, which may lie in I_r rather than J_r. The formalization uses the
  stronger conclusion available from the proof of Cor 1.13 bullet 1 (`cellSdpUpper1_tail`: the witness is a future-arrow
  tail), so Lemma 7.8 is proved as stated. Separately, Lemma 7.6 is proved by restarting the hat walk at a deterministic
  time (Markov property of P̂ and a Cauchy-Schwarz comparison with the free walk), which is the paper's RN route.
