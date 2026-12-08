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
import BipolarUniversality.Internal.Anchors.example_strong_baxter

/-!
# Section 1.4: bipolar-oriented maps corresponding to strong Baxter permutations

`paper.txt:L749-777`, PDF p. 13.  `ω_{a,b} = q^{a+b} 1_{{a=1} ∪ {b=1}}` where `q ∈ (0,1)` is the unique solution of `q³ = (1-q)²`; `c = (1-q)/(1-q+q²+q³)`, `ν(1,-1) = c`, `ν(0,0) = c q²`, `ν(-x,0) = c q^{x+2}` for `x ≥ 1`, `ν(0,y) = c q^{y+2}` for `y ≥ 1`; `ρ = -(1-q)/2` and `γ = ((4/π) arccos((1-q)/2))^{1/2}`.
Formalized as: there is a `Weights` structure (i.e. weights satisfying (1.3)-(1.5), with some `η > 0`) whose `ω` is the displayed
one and whose step law `ν` (`Weights.nuMass`: `ν(1,-1) = nuMass east`, `ν(-x,y) = nuMass (face x y)`) and parameters
`ρ` (`Weights.rho`, (1.9)) and `γ` (`gammaOf`, (1.10)) are the stated ones.  Steps not listed have `ν`-mass `0` (they have no weight).
This is the §1.4 batch of ruling R1 (the [BGSP26] forward references are out of scope); the numerical approximations in the text are not stated.
The claim "`q` is the unique solution in `(0,1)`" is the first conjunct (`∃!`); the second conjunct is about any such `q`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann
open scoped NNReal ENNReal

/-- §1.4, strong Baxter: `q ∈ (0,1)` is unique with `q³ = (1-q)²`, and for it `ω_{a,b} = q^{a+b} 1_{a=1 ∨ b=1}` gives
`ν(1,-1) = c = (1-q)/(1-q+q²+q³)`, `ν(-x,y) = c q^{x+y+2}` if `x = 0 ∨ y = 0` (else `0`), `ρ = -(1-q)/2`,
`γ = ((4/π) arccos((1-q)/2))^{1/2}`. -/
theorem example_strong_baxter :
    (∃! q : ℝ, 0 < q ∧ q < 1 ∧ q ^ 3 = (1 - q) ^ 2) ∧
    ∀ q : ℝ, 0 < q → q < 1 → q ^ 3 = (1 - q) ^ 2 →
      ∃ W : Weights,
        (∀ a b : ℕ+, W.ω a b =
          if a = 1 ∨ b = 1 then Real.toNNReal (q ^ ((a : ℕ) + (b : ℕ))) else 0) ∧
        W.nuMass Step.east = ENNReal.ofReal ((1 - q) / (1 - q + q ^ 2 + q ^ 3)) ∧
        (∀ x y : ℕ, W.nuMass (Step.face x y) =
          if x = 0 ∨ y = 0 then ENNReal.ofReal ((1 - q) / (1 - q + q ^ 2 + q ^ 3) * q ^ (x + y + 2)) else 0) ∧
        W.rho = -((1 - q) / 2) ∧
        gammaOf W = Real.sqrt (4 / Real.pi * Real.arccos ((1 - q) / 2)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.example_strong_baxter
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
