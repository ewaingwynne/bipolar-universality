/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Frozen.Walk.Zwalk

/-!
# `tauNeg`: the stopping time `τ`

(4.7), `paper.txt:L1700-1712`, PDF p. 29: `τ := inf{n ≥ 1 : 𝓛(n) < 0}`, for the KMSW encoding walk
`𝒵 = (𝓛, 𝓡) : ℤ≥0 → ℤ²` of `(M_{0,∞}, λ_0)`, normalised by `𝒵(0) = (0, 0)`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann

/-- `τ = inf{n ≥ 1 : 𝓛(n) < 0}` (4.7), in `ℕ∞` (`⊤` if the set is empty), for the walk `𝒵 = Zwalk ξ` with increments
`ξ 1, ξ 2, …` (the increments of the walk of `M_{0,∞}`). -/
noncomputable def tauNeg (ξ : ℤ → Step) : ℕ∞ :=
  ⨅ n ∈ {n : ℕ | 1 ≤ n ∧ (Zwalk ξ n).1 < 0}, (n : ℕ∞)

end BipolarUniversality
