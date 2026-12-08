module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatRevReflMap
public import BipolarBusemann.Frozen.Maps.weight
public import BipolarBusemann.Frozen.Maps.Mnlr

/-!
# Section 7: reversal + reflection on classes `Mnlr n ℓ r` (Lemma 7.8, Step 2)

`revReflClass : Mnlr n ℓ r → Mnlr n ℓ r` is induced by `revReflMap` on representatives.  It is an involution and
preserves the weight `∏ ω_{a,b}^{f_{a,b}}` (`weight_revReflClass`): reversal swaps the left and right boundary
of each face, the reflection swaps them back, so face types are unchanged.  Consequently
`uTiltedMass W (revRefl p)` differs from `uTiltedMass W p` only through the mark law.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarUniversality.Section7

open BipolarBusemann

namespace revReflMap

variable {N N' : ℕ} {M : DirectedMapWithMissing (Fin N)} {M' : DirectedMapWithMissing (Fin N')}

/-- `revReflMap` respects isomorphisms. -/
def diso (h : DIso M M') : DIso (revReflMap M) (revReflMap M') where
  e := h.e
  edgeInv := h.edgeInv
  rot := fun d => by
    show h.e (M.toCombinatorialMap.rot⁻¹ d) = M'.toCombinatorialMap.rot⁻¹ (h.e d)
    rw [eq_comm, Equiv.Perm.inv_eq_iff_eq, ← h.rot]
    simp
  missing := fun d => h.missing d
  tail := fun d => by
    rw [tail_iff, tail_iff, h.tail, h.edgeInv]
  outer := fun d => by
    rw [isOuter_iff, isOuter_iff, h.outer, h.edgeInv]

theorem faceType_eq (hM : ∀ d, ¬ M.missing d) (d : Fin N) :
    faceType (revReflMap M) (fun d => hM d) d = faceType M hM (M.toCombinatorialMap.edgeInv d) := by
  unfold faceType
  congr 1
  · refine Nat.card_congr (M.toCombinatorialMap.edgeInv.subtypeEquiv fun e => ?_)
    rw [sameCycle_face_iff, tail_iff]
  · refine Nat.card_congr (M.toCombinatorialMap.edgeInv.subtypeEquiv fun e => ?_)
    rw [sameCycle_face_iff, tail_iff]

theorem faceCount_eq (hM : ∀ d, ¬ M.missing d) (a b : ℕ) :
    faceCount (revReflMap M) (fun d => hM d) a b = faceCount M hM a b := by
  unfold faceCount
  let eq : CombinatorialMap.FaceQuotient (revReflMap M).toCombinatorialMap ≃
      CombinatorialMap.FaceQuotient M.toCombinatorialMap :=
    Quotient.congr M.toCombinatorialMap.edgeInv fun x y => sameCycle_face_iff M x y
  refine Nat.card_congr (eq.subtypeEquiv fun q => ?_)
  induction q using Quotient.inductionOn with
  | _ d0 =>
    constructor
    · rintro ⟨d, hd, ho, ht⟩
      refine ⟨M.toCombinatorialMap.edgeInv d, ?_, fun ho' => ho ((isOuter_iff M d).mpr ho'), ?_⟩
      · have hd' : Quotient.mk _ d = Quotient.mk _ d0 := hd
        have := Quotient.exact hd'
        exact Quotient.sound ((sameCycle_face_iff M d d0).mp this)
      · rw [← faceType_eq hM]; exact ht
    · rintro ⟨d', hd', ho', ht'⟩
      refine ⟨M.toCombinatorialMap.edgeInv d', ?_, fun ho => ho' ?_, ?_⟩
      · have := Quotient.exact hd'
        refine Quotient.sound ?_
        change (revReflMap M).toCombinatorialMap.faceSucc.SameCycle _ _
        rw [sameCycle_face_iff, M.toCombinatorialMap.edgeInv_invol]
        exact this
      · have := (isOuter_iff M (M.toCombinatorialMap.edgeInv d')).mp ho
        rwa [M.toCombinatorialMap.edgeInv_invol] at this
      · rw [faceType_eq hM, M.toCombinatorialMap.edgeInv_invol]; exact ht'

end revReflMap

/-- Representatives: reversal followed by reflection. -/
noncomputable def revReflRep {n ℓ r : ℕ} (M : Rep n ℓ r) : Rep n ℓ r :=
  ⟨revReflMap M.1, revReflMap.isMnLR M.2⟩

theorem weightRep_revReflRep (ω : ℕ+ → ℕ+ → NNReal) {n ℓ r : ℕ} (M : Rep n ℓ r) :
    weightRep ω (revReflRep M) = weightRep ω M := by
  unfold weightRep
  exact finprod_congr fun p => by
    rw [show faceCount (revReflRep M).1 (revReflRep M).2.1.noMissing p.1 p.2 =
      faceCount M.1 M.2.1.noMissing p.1 p.2 from revReflMap.faceCount_eq M.2.1.noMissing _ _]

/-- Reversal + reflection on classes. -/
noncomputable def revReflClass {n ℓ r : ℕ} : Mnlr n ℓ r → Mnlr n ℓ r :=
  Quotient.map revReflRep (by
    intro M M' hh
    obtain ⟨h⟩ := hh
    exact ⟨revReflMap.diso h⟩)

theorem revReflClass_mk {n ℓ r : ℕ} (M : Rep n ℓ r) :
    revReflClass (Quotient.mk (isoSetoid n ℓ r) M) = Quotient.mk (isoSetoid n ℓ r) (revReflRep M) :=
  rfl

theorem weight_revReflClass (ω : ℕ+ → ℕ+ → NNReal) {n ℓ r : ℕ} (c : Mnlr n ℓ r) :
    weight ω (revReflClass c) = weight ω c := by
  induction c using Quotient.inductionOn with
  | _ M => exact weightRep_revReflRep ω M

/-- `revReflMap` is an involution up to isomorphism. -/
def revReflMap_revReflMap_diso {N : ℕ} (M : DirectedMapWithMissing (Fin N)) :
    DIso (revReflMap (revReflMap M)) M where
  e := Equiv.refl _
  edgeInv := fun d => rfl
  rot := fun d => by
    show M.toCombinatorialMap.rot⁻¹⁻¹ d = M.toCombinatorialMap.rot d
    simp
  missing := fun d => Iff.rfl
  tail := fun d => by
    show M.tail (M.toCombinatorialMap.edgeInv (M.toCombinatorialMap.edgeInv d)) ↔ M.tail d
    rw [M.toCombinatorialMap.edgeInv_invol]
  outer := fun d => by
    rw [revReflMap.isOuter_iff]
    change (revReflMap M).IsOuter (M.toCombinatorialMap.edgeInv d) ↔ M.IsOuter d
    rw [revReflMap.isOuter_iff, M.toCombinatorialMap.edgeInv_invol]

theorem revReflClass_revReflClass {n ℓ r : ℕ} (c : Mnlr n ℓ r) :
    revReflClass (revReflClass c) = c := by
  induction c using Quotient.inductionOn with
  | _ M => exact Quotient.sound ⟨revReflMap_revReflMap_diso M.1⟩

theorem revReflClass_involutive {n ℓ r : ℕ} :
    Function.Involutive (revReflClass : Mnlr n ℓ r → Mnlr n ℓ r) :=
  revReflClass_revReflClass


end BipolarUniversality.Section7

end
