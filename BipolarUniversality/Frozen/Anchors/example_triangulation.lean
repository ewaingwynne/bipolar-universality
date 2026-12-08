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
import BipolarUniversality.Internal.Anchors.example_triangulation

/-!
# Section 1.4: uniform bipolar-oriented triangulations (also the non-vacuity example for `Weights`)

`paper.txt:L664-690`, PDF p. 12.  `ω_{1,2} = ω_{2,1} = 1` and `ω_{a,b} = 0` otherwise: `ν(1,-1) = ν(-1,0) = ν(0,1) = 1/3`, `ρ = -1/2` and `γ = √(4/3)`.
Formalized as: there is a `Weights` structure (i.e. weights satisfying (1.3)-(1.5), with some `η > 0`) whose `ω` is the displayed
one and whose step law `ν` (`Weights.nuMass`: `ν(1,-1) = nuMass east`, `ν(-x,y) = nuMass (face x y)`) and parameters
`ρ` (`Weights.rho`, (1.9)) and `γ` (`gammaOf`, (1.10)) are the stated ones.  Steps not listed have `ν`-mass `0` (they have no weight).
This is the §1.4 batch of ruling R1 (the [BGSP26] forward references are out of scope); the numerical approximations in the text are not stated.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann
open scoped NNReal ENNReal

/-- §1.4, uniform bipolar-oriented triangulations: `ω_{1,2} = ω_{2,1} = 1`, all other `ω_{a,b} = 0`; `ν(1,-1) = ν(-1,0) = ν(0,1) = 1/3`,
`ρ = -1/2`, `γ = √(4/3)`. This is also a witness that `Weights` is inhabited. -/
theorem example_triangulation :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b = if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 1 else 0) ∧
      W.nuMass Step.east = 1 / 3 ∧ W.nuMass (Step.face 1 0) = 1 / 3 ∧ W.nuMass (Step.face 0 1) = 1 / 3 ∧
      (∀ x y : ℕ, (x, y) ≠ (1, 0) → (x, y) ≠ (0, 1) → W.nuMass (Step.face x y) = 0) ∧
      W.rho = -1 / 2 ∧ gammaOf W = Real.sqrt (4 / 3) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.example_triangulation
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
