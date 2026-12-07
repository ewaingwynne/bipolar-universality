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
