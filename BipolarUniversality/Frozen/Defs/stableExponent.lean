/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic

/-! # `stableExponent`: characteristic exponent of a strictly stable Lévy process

-/

@[expose] public section

namespace BipolarUniversality

/-- The characteristic exponent of a strictly `α`-stable Lévy process (`α ≠ 1`) with scale `c` and skewness `β`
(the parametrisation in which `β = (C⁺ - C⁻)/(C⁺ + C⁻)` for Lévy measure `α C^± |x|^{-α-1} dx`, i.e. the paper's
footnote 8): `Ψ(u) = c |u|^α (1 - i β tan(π α / 2) sign u)`, so that `E exp(i u Z_t) = exp(-t Ψ(u))`. -/
noncomputable def stableExponent (α c β : ℝ) (u : ℝ) : ℂ :=
  (c : ℂ) * ((|u| ^ α : ℝ) : ℂ) *
    (1 - Complex.I * (β : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ) *
      ((if 0 < u then (1 : ℝ) else if u < 0 then -1 else 0 : ℝ) : ℂ))

end BipolarUniversality
