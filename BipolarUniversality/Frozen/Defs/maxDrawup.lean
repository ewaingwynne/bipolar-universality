/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Infrastructure.Brownian.Wiener

/-! # `maxDrawup`: the maximal drawup functional on `[0,1]`

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open BipolarBusemann.Infrastructure.Brownian

/-- `sup_{t ∈ [0,1]} (f(t) - inf_{s ∈ [0,t]} f(s))` for a continuous path `f`. -/
noncomputable def maxDrawup (f : ContPath) : ℝ :=
  ⨆ t : Set.Icc (0 : ℝ≥0) 1, (f.1 t - ⨅ s : Set.Icc (0 : ℝ≥0) t, f.1 s)

end BipolarUniversality
