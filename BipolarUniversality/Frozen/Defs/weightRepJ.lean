/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.faceCount
public import BipolarBusemann.Frozen.Maps.IsMnLR
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.NNReal.Defs

/-!
# `weightRepJ`: the weight `∏_{(x,y) ∈ 𝒥 \ {(1,-1)}} (ω_{y+1,-x+1})^{f_{y+1,-x+1}(𝔪)}` of (3.5)

Lemma 3.5, (3.5), `paper.txt:L1540-1553`, PDF p. 26: the product runs over the face steps `(x, y) ∈ 𝒥 \ {(1,-1)}`
(in the notation of the lemma, `x ≤ 0` the first coordinate of the step vector, face type `(y+1, -x+1)`); with the
frozen `Step.face x y` (the step `(-x, y)`) the factor is `ω_{y+1, x+1} ^ f_{y+1, x+1}`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann
open scoped NNReal

/-- `∏_{(x,y) ∈ 𝒥 \ {(1,-1)}} (ω_{y+1,x+1})^{f_{y+1,x+1}(M)}` for a representative `M ∈ M_{n,ℓ,r}` (a `finprod`; only
finitely many exponents are nonzero; the factor of an absent face type is `1`, `0^0 = 1`). -/
noncomputable def weightRepJ (ω : ℕ+ → ℕ+ → ℝ≥0) (𝒥 : Set Step) {n ℓ r : ℕ} (M : Rep n ℓ r) : ℝ≥0 :=
  ∏ᶠ p : ℕ × ℕ, ∏ᶠ (_ : Step.face p.1 p.2 ∈ 𝒥),
    ω p.2.succPNat p.1.succPNat ^ faceCount M.1 M.2.1.noMissing (p.2 + 1) (p.1 + 1)

end BipolarUniversality
