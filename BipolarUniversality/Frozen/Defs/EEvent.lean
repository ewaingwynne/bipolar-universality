/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Frozen.Defs.tauNeg

/-!
# `EEvent`: the events `E^k_{ij}`

(4.8), `paper.txt:L1714-1718`, PDF p. 29: for `i ≥ k ≥ 1` and `j ≥ 0`,
`E^k_{ij} := {𝓛(τ) = -k and 𝒵(τ) - 𝒵(τ - 1) = (-i, j)}`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann

/-- `E^k_{ij} = {𝓛(τ) = -k and 𝒵(τ) - 𝒵(τ - 1) = (-i, j)}` (4.8) (with `τ < ∞` implicit in the paper; `τ = n`
for a natural number `n`), as a set of two-sided step sequences. -/
def EEvent (k i j : ℕ) : Set (ℤ → Step) :=
  {ξ | ∃ n : ℕ, tauNeg ξ = (n : ℕ∞) ∧ (Zwalk ξ n).1 = -(k : ℤ) ∧
    Zwalk ξ n - Zwalk ξ ((n : ℤ) - 1) = (-(i : ℤ), (j : ℤ))}

end BipolarUniversality
