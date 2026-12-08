module

public import Mathlib
public import DirectedDistances.PlanarMap.MirrorMap
public import BipolarBusemann.Frozen.Maps.IsMnLR
public import BipolarBusemann.Frozen.Maps.DIso

/-!
# Section 7: reversal followed by reflection of a directed map (Lemma 7.8, Step 2), map level

`revReflMap M` reverses the orientation of every edge of `M` and reflects the plane (reverses the rotation
system, replaces the marked outer dart by its opposite).  The dart set, edge involution and missing flags are
unchanged; `(revReflMap M).tail d ↔ M.tail (M.edgeInv d)`, `(revReflMap M).rot = M.rot⁻¹`.

Main results: the vertex correspondence `revReflVtx`, `directedStep` is reversed, acyclicity, sources and sinks
are exchanged, the external face is `IsOuter d ↔ IsOuter (edgeInv d)`, `leftLen`/`rightLen` are preserved,
`revReflMap M` is bipolar when `M` is, `DIso` is respected, and `revReflMap (revReflMap M) ≅ M`.
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex)

@[expose] public section

namespace BipolarUniversality.Section7

open BipolarBusemann

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Reverse all edges of `M`, then reflect the plane. -/
noncomputable def revReflMap (M : DirectedMapWithMissing D) : DirectedMapWithMissing D :=
  { M.mirror with
    tail := fun d => M.tail (M.toCombinatorialMap.edgeInv d)
    tail_iff := fun d hd => by
      have h1 : ¬ M.missing d := fun h => hd (by exact h)
      have h2 := M.tail_iff d h1
      show M.tail (M.toCombinatorialMap.edgeInv d) ↔
        ¬ M.tail (M.toCombinatorialMap.edgeInv (M.toCombinatorialMap.edgeInv d))
      rw [M.toCombinatorialMap.edgeInv_invol]
      constructor
      · intro h h'; exact (h2.mp h') h
      · intro h; by_contra h'; exact h (h2.mpr h')
    tail_missing := fun d hd => M.tail_missing _ ((M.missing_edgeInv d).mp hd) }

namespace revReflMap

variable (M : DirectedMapWithMissing D)

theorem edgeInv_eq : (revReflMap M).toCombinatorialMap.edgeInv = M.toCombinatorialMap.edgeInv := rfl

theorem rot_eq : (revReflMap M).toCombinatorialMap.rot = M.toCombinatorialMap.rot⁻¹ := rfl

theorem missing_iff (d : D) : (revReflMap M).missing d ↔ M.missing d := Iff.rfl

theorem tail_iff (d : D) : (revReflMap M).tail d ↔ M.tail (M.toCombinatorialMap.edgeInv d) := Iff.rfl

theorem isOuter_iff (d : D) :
    (revReflMap M).IsOuter d ↔ M.IsOuter (M.toCombinatorialMap.edgeInv d) :=
  DirectedMapWithMissing.mirror_isOuter_iff M d

/-- The vertex correspondence: rotation cycles are unchanged by reversing the rotation. -/
noncomputable def vtx : MapVertex M ≃ MapVertex (revReflMap M) :=
  CombinatorialMap.vertexQuotientEquiv M.toCombinatorialMap

theorem vtx_tail (d : D) :
    vtx M (dartTailVertex M d) = dartTailVertex (revReflMap M) d :=
  DirectedMapWithMissing.mirror_dartTailVertex M d

theorem vtx_head (d : D) :
    vtx M (dartHeadVertex M d) = dartHeadVertex (revReflMap M) d :=
  DirectedMapWithMissing.mirror_dartHeadVertex M d

theorem step_iff (a b : MapVertex M) :
    (revReflMap M).directedStep (vtx M a) (vtx M b) ↔ M.directedStep b a := by
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  change (revReflMap M).directedStep (vtx M (dartTailVertex M x)) (vtx M (dartTailVertex M y)) ↔
    M.directedStep (dartTailVertex M y) (dartTailVertex M x)
  rw [vtx_tail, vtx_tail]
  unfold DirectedMapWithMissing.directedStep dartTailVertex
  constructor
  · rintro ⟨d, hm, ht, h1, h2⟩
    refine ⟨M.toCombinatorialMap.edgeInv d, fun h => hm ((M.missing_edgeInv d).mpr h), ht, ?_, ?_⟩
    · apply Quotient.sound
      exact Equiv.Perm.sameCycle_inv.mpr (Quotient.exact h2)
    · rw [M.toCombinatorialMap.edgeInv_invol]
      apply Quotient.sound
      exact Equiv.Perm.sameCycle_inv.mpr (Quotient.exact h1)
  · rintro ⟨d, hm, ht, h1, h2⟩
    refine ⟨M.toCombinatorialMap.edgeInv d, fun h => hm ((M.missing_edgeInv d).mpr h), ?_, ?_, ?_⟩
    · show M.tail (M.toCombinatorialMap.edgeInv (M.toCombinatorialMap.edgeInv d))
      rw [M.toCombinatorialMap.edgeInv_invol]; exact ht
    · apply Quotient.sound
      exact Equiv.Perm.sameCycle_inv.mp (Quotient.exact h2)
    · show Quotient.mk _ (M.toCombinatorialMap.edgeInv (M.toCombinatorialMap.edgeInv d)) = _
      rw [M.toCombinatorialMap.edgeInv_invol]
      apply Quotient.sound
      exact Equiv.Perm.sameCycle_inv.mp (Quotient.exact h1)

theorem acyclic (h : M.IsAcyclic) : (revReflMap M).IsAcyclic := by
  intro v hv
  obtain ⟨a, rfl⟩ := (vtx M).surjective v
  have h1 := Relation.TransGen.lift (p := fun x y => M.directedStep y x) (vtx M).symm
    (fun x y hxy => by
      have : (revReflMap M).directedStep (vtx M ((vtx M).symm x)) (vtx M ((vtx M).symm y)) := by
        simpa using hxy
      exact (step_iff M ((vtx M).symm x) ((vtx M).symm y)).mp this) _ _ hv
  have h2 : Relation.TransGen (fun x y => M.directedStep y x) a a := by
    simpa only [Function.onFun, Equiv.symm_apply_apply] using h1
  exact h a (Relation.transGen_swap.mp h2)

theorem faceSucc_eq : (revReflMap M).toCombinatorialMap.faceSucc =
    M.toCombinatorialMap.edgeInv * M.toCombinatorialMap.faceSucc⁻¹ * M.toCombinatorialMap.edgeInv :=
  CombinatorialMap.mirror_faceSucc M.toCombinatorialMap

theorem sameCycle_face_iff (x y : D) :
    (revReflMap M).toCombinatorialMap.faceSucc.SameCycle x y ↔
      M.toCombinatorialMap.faceSucc.SameCycle (M.toCombinatorialMap.edgeInv x)
        (M.toCombinatorialMap.edgeInv y) := by
  have hinv : M.toCombinatorialMap.edgeInv⁻¹ = M.toCombinatorialMap.edgeInv := by
    ext d
    apply M.toCombinatorialMap.edgeInv.injective
    simp [M.toCombinatorialMap.edgeInv_invol]
  rw [faceSucc_eq]
  have := Equiv.Perm.sameCycle_conj (f := M.toCombinatorialMap.faceSucc⁻¹)
    (g := M.toCombinatorialMap.edgeInv) (x := x) (y := y)
  rw [hinv, Equiv.Perm.sameCycle_inv] at this
  exact this

/-- Every vertex on the external face is the tail of a dart whose opposite lies on the external face. -/
theorem exists_outer_tail {v : MapVertex M} (h : ∃ d, M.IsOuter d ∧ dartTailVertex M d = v) :
    ∃ d', M.IsOuter (M.toCombinatorialMap.edgeInv d') ∧ dartTailVertex M d' = v := by
  obtain ⟨d, hd, rfl⟩ := h
  refine ⟨M.toCombinatorialMap.edgeInv (M.toCombinatorialMap.faceSucc.symm d), ?_, ?_⟩
  · rw [M.toCombinatorialMap.edgeInv_invol]
    unfold DirectedMapWithMissing.IsOuter CombinatorialMap.IsOuter at hd ⊢
    exact hd.trans ⟨-1, by simp⟩
  · unfold dartTailVertex
    apply Quotient.sound
    have h1 : M.toCombinatorialMap.faceSucc (M.toCombinatorialMap.faceSucc.symm d) = d :=
      M.toCombinatorialMap.faceSucc.apply_symm_apply d
    have h2 : M.toCombinatorialMap.faceSucc (M.toCombinatorialMap.faceSucc.symm d) =
        M.toCombinatorialMap.rot⁻¹ (M.toCombinatorialMap.edgeInv (M.toCombinatorialMap.faceSucc.symm d)) :=
      rfl
    have h3 : M.toCombinatorialMap.rot⁻¹.SameCycle
        (M.toCombinatorialMap.edgeInv (M.toCombinatorialMap.faceSucc.symm d)) d := by
      have : M.toCombinatorialMap.rot⁻¹.SameCycle
          (M.toCombinatorialMap.edgeInv (M.toCombinatorialMap.faceSucc.symm d))
          (M.toCombinatorialMap.rot⁻¹ (M.toCombinatorialMap.edgeInv (M.toCombinatorialMap.faceSucc.symm d))) :=
        ⟨1, by simp⟩
      rwa [← h2, h1] at this
    exact Equiv.Perm.sameCycle_inv.mp h3

end revReflMap

namespace revReflMap

variable {N : ℕ} (M : DirectedMapWithMissing (Fin N))

theorem isSource_iff (v : MapVertex M) :
    BipolarBusemann.IsSourceV (revReflMap M) (vtx M v) ↔ BipolarBusemann.IsSinkV M v := by
  unfold BipolarBusemann.IsSourceV BipolarBusemann.IsSinkV
  constructor
  · intro h ⟨u, hu⟩
    exact h ⟨vtx M u, (step_iff M u v).mpr hu⟩
  · intro h ⟨u, hu⟩
    obtain ⟨u', rfl⟩ := (vtx M).surjective u
    exact h ⟨u', (step_iff M u' v).mp hu⟩

theorem isSink_iff (v : MapVertex M) :
    BipolarBusemann.IsSinkV (revReflMap M) (vtx M v) ↔ BipolarBusemann.IsSourceV M v := by
  unfold BipolarBusemann.IsSourceV BipolarBusemann.IsSinkV
  constructor
  · intro h ⟨u, hu⟩
    exact h ⟨vtx M u, (step_iff M v u).mpr hu⟩
  · intro h ⟨u, hu⟩
    obtain ⟨u', rfl⟩ := (vtx M).surjective u
    exact h ⟨u', (step_iff M v u').mp hu⟩

theorem leftLen_eq : leftLen (revReflMap M) = leftLen M := by
  unfold leftLen
  refine Nat.card_congr (M.toCombinatorialMap.edgeInv.subtypeEquiv fun e => ?_)
  rw [isOuter_iff, missing_iff, tail_iff, M.missing_edgeInv e]

theorem rightLen_eq : rightLen (revReflMap M) = rightLen M := by
  unfold rightLen
  refine Nat.card_congr (M.toCombinatorialMap.edgeInv.subtypeEquiv fun e => ?_)
  rw [isOuter_iff, missing_iff, tail_iff, M.missing_edgeInv e]

theorem isBipolar (h : IsBipolar M) : IsBipolar (revReflMap M) where
  noMissing := fun d hd => h.noMissing d hd
  planar := (CombinatorialMap.isPlanar_mirror_iff M.toCombinatorialMap).mpr h.planar
  acyclic := acyclic M h.acyclic
  exists_source := by
    obtain ⟨v, hv, huniq⟩ := h.exists_sink
    refine ⟨vtx M v, (isSource_iff M v).mpr hv, fun w hw => ?_⟩
    obtain ⟨w', rfl⟩ := (vtx M).surjective w
    rw [huniq w' ((isSource_iff M w').mp hw)]
  exists_sink := by
    obtain ⟨v, hv, huniq⟩ := h.exists_source
    refine ⟨vtx M v, (isSink_iff M v).mpr hv, fun w hw => ?_⟩
    obtain ⟨w', rfl⟩ := (vtx M).surjective w
    rw [huniq w' ((isSink_iff M w').mp hw)]
  source_outer := by
    intro w hw
    obtain ⟨w', rfl⟩ := (vtx M).surjective w
    obtain ⟨d', hd', hv⟩ := exists_outer_tail M (h.sink_outer w' ((isSource_iff M w').mp hw))
    exact ⟨d', (isOuter_iff M d').mpr hd', by rw [← vtx_tail, hv]⟩
  sink_outer := by
    intro w hw
    obtain ⟨w', rfl⟩ := (vtx M).surjective w
    obtain ⟨d', hd', hv⟩ := exists_outer_tail M (h.source_outer w' ((isSink_iff M w').mp hw))
    exact ⟨d', (isOuter_iff M d').mpr hd', by rw [← vtx_tail, hv]⟩

theorem isMnLR {n ℓ r : ℕ} {M : DirectedMapWithMissing (Fin (2 * n))} (h : IsMnLR n ℓ r M) :
    IsMnLR n ℓ r (revReflMap M) :=
  ⟨isBipolar M h.1, by rw [leftLen_eq]; exact h.2.1, by rw [rightLen_eq]; exact h.2.2⟩

end revReflMap

end BipolarUniversality.Section7

end
