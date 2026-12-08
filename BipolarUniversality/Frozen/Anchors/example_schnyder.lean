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
import BipolarUniversality.Internal.Anchors.example_schnyder

/-!
# Section 1.4: Schnyder-wood decorated maps

`paper.txt:L729-748`, PDF pp. 12-13, (1.24).  `ω_{a,b} = 2^{-a} 1_{b=2}`, `a, b ≥ 1`: `ν(1,-1) = 1/2`, `ν(-1,y) = 2^{-y-2}` for `y ≥ 0`, `ρ = -1/√2` and `γ = 1`.
Formalized as: there is a `Weights` structure (i.e. weights satisfying (1.3)-(1.5), with some `η > 0`) whose `ω` is the displayed
one and whose step law `ν` (`Weights.nuMass`: `ν(1,-1) = nuMass east`, `ν(-x,y) = nuMass (face x y)`) and parameters
`ρ` (`Weights.rho`, (1.9)) and `γ` (`gammaOf`, (1.10)) are the stated ones.  Steps not listed have `ν`-mass `0` (they have no weight).
This is the §1.4 batch of ruling R1 (the [BGSP26] forward references are out of scope); the numerical approximations in the text are not stated.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann
open scoped NNReal ENNReal

/-- §1.4, Schnyder-wood decorated maps (1.24): `ω_{a,b} = 2^{-a} 1_{b=2}`; `ν(1,-1) = 1/2`, `ν(-1,y) = 2^{-y-2}` (and `ν(-x,y) = 0`
for `x ≠ 1`), `ρ = -1/√2`, `γ = 1`. -/
theorem example_schnyder :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b = if b = 2 then (1 / 2 : ℝ≥0) ^ (a : ℕ) else 0) ∧
      W.nuMass Step.east = 1 / 2 ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) = if x = 1 then (1 / 2 : ℝ≥0∞) ^ (y + 2) else 0) ∧
      W.rho = -(1 / Real.sqrt 2) ∧ gammaOf W = 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.example_schnyder
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
