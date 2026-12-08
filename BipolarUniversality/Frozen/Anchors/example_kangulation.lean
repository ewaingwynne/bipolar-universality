/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarUniversality.Frozen.Defs.gammaOf
public import Mathlib
import BipolarUniversality.Internal.Anchors.example_kangulation

/-!
# Section 1.4: bipolar-oriented `k`-angulations

`paper.txt:L713-728`, PDF p. 12.  Fix `k ≥ 3`.  `ω_{a,b} = 2/((k-1)(k-2)) 1_{a+b=k}`: `ν(1,-1) = (k-2)/k`, `ν(-x,y) = 2/(k(k-1)) 1_{x+y=k-2}` for `x, y ≥ 0`, `ρ = -1/2` and `γ = √(4/3)`.
Formalized as: there is a `Weights` structure (i.e. weights satisfying (1.3)-(1.5), with some `η > 0`) whose `ω` is the displayed
one and whose step law `ν` (`Weights.nuMass`: `ν(1,-1) = nuMass east`, `ν(-x,y) = nuMass (face x y)`) and parameters
`ρ` (`Weights.rho`, (1.9)) and `γ` (`gammaOf`, (1.10)) are the stated ones.  Steps not listed have `ν`-mass `0` (they have no weight).
This is the §1.4 batch of ruling R1 (the [BGSP26] forward references are out of scope); the numerical approximations in the text are not stated.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann
open scoped NNReal ENNReal

/-- §1.4, bipolar-oriented `k`-angulations (`k ≥ 3`): `ω_{a,b} = 2/((k-1)(k-2)) 1_{a+b=k}`; `ν(1,-1) = (k-2)/k`,
`ν(-x,y) = 2/(k(k-1)) 1_{x+y=k-2}`, `ρ = -1/2`, `γ = √(4/3)`. -/
theorem example_kangulation (k : ℕ) (hk : 3 ≤ k) :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b =
        if (a : ℕ) + (b : ℕ) = k then 2 / (((k - 1 : ℕ) : ℝ≥0) * ((k - 2 : ℕ) : ℝ≥0)) else 0) ∧
      W.nuMass Step.east = ((k - 2 : ℕ) : ℝ≥0∞) / (k : ℝ≥0∞) ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) =
        if x + y = k - 2 then 2 / ((k : ℝ≥0∞) * ((k - 1 : ℕ) : ℝ≥0∞)) else 0) ∧
      W.rho = -1 / 2 ∧ gammaOf W = Real.sqrt (4 / 3) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.example_kangulation k hk
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
