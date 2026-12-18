/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.isoSetoid
public import BipolarBusemann.Frozen.Maps.faceCount
public import BipolarBusemann.Frozen.Maps.IsMnLR

/-! # `FacesIn`: maps all of whose non-external faces have types coming from a step subset `𝒥`

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann

/-- The class `c ∈ M_{n,ℓ,r}` has only non-external faces of types `(y + 1, x + 1)` with `Step.face x y ∈ 𝒥`: for every
representative `M` of `c` and every type `(a, b)` of which `M` has a non-external face, `(a, b) = (y + 1, x + 1)` for some
`Step.face x y ∈ 𝒥`. (Face counts are isomorphism invariants, so "every representative" is "some representative".) -/
def FacesIn (𝒥 : Set Step) {n ℓ r : ℕ} (c : Mnlr n ℓ r) : Prop :=
  ∀ M : Rep n ℓ r, Quotient.mk (isoSetoid n ℓ r) M = c →
    ∀ a b : ℕ, faceCount M.1 M.2.1.noMissing a b ≠ 0 →
      ∃ x y : ℕ, Step.face x y ∈ 𝒥 ∧ a = y + 1 ∧ b = x + 1

end BipolarUniversality
