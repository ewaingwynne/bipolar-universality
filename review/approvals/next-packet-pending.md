# Items queued for the M1+M2 author packet

- **Thm 1.6, negative times.** The paper writes X(−·)|[0,∞). For a càdlàg limit, t ↦ X(−t) is làdcàg; DLQG1
  formalizes the right-continuous reversal t ↦ X((−t)−) (`wholeLineGlueZero`; DLQG1 CORRESPONDENCE.md:22 flags
  that the paper is silent). Proposed default: follow DLQG1 (state convergence in D(ℝ) to the glued process
  whose negative half is the right-continuous modification of X(−·)). To be decided with the exact Lean text.
- **Thm 1.6, stable laws.** Proposed: a frozen predicate for strictly α-stable Lévy laws on D[0,∞) specified by
  (α, scale, skewness) via the characteristic exponent (DLQG1 `StablePartitionLaw` style), with the paper's
  skewness convention (footnote 8).
- **Thm 1.6, statement strength (S1 Q1).** The paper states the limit's type (α = d/2, subordinator / spectrally
  positive, skewness −sk, independence of the halves) without the scale; its proof gives the explicit Lévy measures
  from the tail constants of Thm 1.9. Default: freeze the paper's form (∃ scales, exact α and skewness); the strong
  form becomes a graph node.
- **Prop 4.3 form (S1 T1/P8).** paper.txt drops the complex-conjugate bars in (4.5)/(4.6); the frozen statement
  follows the PDF. Default: freeze the identity as displayed in the PDF (with the conjugates), on t ∈ (−r, r).
- **Cor 1.13, boundaries of M_{0,n} (S4 Q3).** The paper defines the lower/upper boundary twice (L639–641, and
  "see Definition 3.2 for an alternative definition"). Default: Def 3.2 reading (lower = LL ∪ LR, upper =
  UL ∪ UR), with the stated outgoing/incoming non-missing edge conditions; "to the right of λ₀" = on LR at
  index ≥ 1. The two readings can differ only at dead vertices, which the edge conditions exclude.
- **Prop 5.7 (FYI, strengthening).** The candidate anchor (a) proves continuous extension on the full r₀ (the paper
  says "after possibly shrinking r₀"); anchor (b) keeps `∃ r₁ ≤ r₀`. The value at 0 is S(0), pinned by (ii)
  (continuity of S on (−r₀, r₀) includes t = 0). Both are proved in a probe (`review/plans/harmonic-design.md`
  App. A). Default: freeze as is (a proved strengthening, as in Busemann R4 S-a/b/c).
- **Thm 1.6 conventions (design D-C, `review/plans/fclt-design.md` §6).** Q-A negative-time convention (default:
  DLQG1 right-continuous reversal, `wholeLineGlueZero`); Q-B stable-law predicate (default: characteristic exponent
  c|u|^α(1 − iβ tan(πα/2) sign u), Samorodnitsky–Taqqu, with independent increments; alternatives: Lévy-measure
  form, path-level conjuncts); Q-C scales ∃ (default) vs explicit; Q-D k ∈ ℕ with (k+1)^{−2/d} X(⌊(k+1)t⌋)
  (default, DLQG1 precedent; a reindexing of the integer sequence) vs literal real k; Q-E ambient space DLQG1's
  whole-line càdlàg space with the local-J1 metric (default).
- **§7/§8 modeling (design D-D, `review/plans/section7-design.md` §1 and adjudication).** `StageVtx` (non-missing
  edges of the KMSW stage) as the formal cell M_{0,n}; `DiagWeights` (a = b only, (1.3)–(1.4), no (1.5)) for §8 rather
  than changing the sealed `Weights`; Prop 1.14 with the maximal-drawup functional (E-2) and σ_{L⁰} from ν⁰.
