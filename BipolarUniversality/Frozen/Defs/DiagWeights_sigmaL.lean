/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Step_vec
public import BipolarUniversality.Frozen.Defs.DiagWeights_nu

/-!
# `DiagWeights.sigmaL`: the constant `σ_{L⁰}`

`paper.txt:L939-942`, PDF p. 15: "`σ_{L⁰}` is computed from `ν⁰` as in (1.7)", i.e. `σ_{L⁰}² = Var(L⁰(1))` is the
variance of the first coordinate of a step of law `ν⁰`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `σ_{L⁰} = √Var(L⁰(1))`, the standard deviation of the first coordinate of a `ν⁰`-distributed step. -/
noncomputable def DiagWeights.sigmaL (D : DiagWeights) : ℝ :=
  Real.sqrt (variance (fun s : Step => ((s.vec.1 : ℤ) : ℝ)) D.nu)

end BipolarUniversality
