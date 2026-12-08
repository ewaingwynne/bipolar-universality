module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.Cor26Main
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.instIsProbabilityMeasureNu
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.walkPrefix
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.isoSetoid
public import BipolarBusemann.Frozen.KMSW.ConeWalk
public import BipolarBusemann.Frozen.KMSW.coneEvent
public import BipolarBusemann.Frozen.KMSW.KReps
public import BipolarBusemann.Frozen.KMSW.runSteps
public import BipolarUniversality.Frozen.Defs.FacesIn
public import BipolarUniversality.Frozen.Defs.weightRepJ

/-!
# Lemma 3.5, proof (KMSW bijection and law of the encoded map for walks with steps in `𝒥`)

The faces of the map encoded by a walk `w` are exactly the face steps of `w` (`Cor26.faceCount` census), so a
cone walk has all steps in `𝒥` iff its map satisfies `FacesIn 𝒥`; the bijection of Theorem 2.5 therefore
restricts, and the cylinder of a `𝒥`-cone walk is the whole fibre of the conditioned law.
-/

@[expose] public section

namespace BipolarUniversality.Lemma35

open BipolarBusemann MeasureTheory
open scoped ENNReal NNReal

theorem mem_facePairs {p : ℕ+ × ℕ+} {w : List Step} :
    p ∈ Cor26.facePairs w ↔ ∃ x y : ℕ, Step.face x y ∈ w ∧ p = (y.succPNat, x.succPNat) := by
  induction w with
  | nil => simp [Cor26.facePairs]
  | cons t w ih =>
    cases t with
    | east => simp [Cor26.facePairs, ih]
    | face x y =>
      simp only [Cor26.facePairs, List.mem_cons, ih]
      constructor
      · rintro (h | ⟨x', y', h, hp⟩)
        · exact ⟨x, y, Or.inl rfl, h⟩
        · exact ⟨x', y', Or.inr h, hp⟩
      · rintro ⟨x', y', h | h, hp⟩
        · cases h; exact Or.inl hp
        · exact Or.inr ⟨x', y', h, hp⟩

theorem faceCount_eq_count {n ℓ r : ℕ} (w : List Step) (c : Mnlr n ℓ r) (hK : KReps (runSteps w) c)
    (M' : Rep n ℓ r) (hM' : Quotient.mk (isoSetoid n ℓ r) M' = c) (a b : ℕ) :
    faceCount M'.1 M'.2.1.noMissing a b = ((Cor26.facePairs w).map Cor26.pairNat).count (a, b) := by
  obtain ⟨M0, h0, ⟨K⟩⟩ := hK
  have D : Nonempty (DIso M0.1 M'.1) := Quotient.exact (h0.trans hM'.symm)
  obtain ⟨D⟩ := D
  rw [← Cor26.faceCount_diso M0.2.1.noMissing M'.2.1.noMissing D]
  have hg := KState.good_runSteps w
  have D2 := Thm25.kisoDiso hg K (KState.kiso (runSteps w) hg)
  have hM'' : ∀ d, ¬ (KState.kmap (runSteps w) hg).missing d := fun d hd =>
    M0.2.1.noMissing (D2.e.symm d) ((D2.missing _).mpr (by simpa using hd))
  rw [Cor26.faceCount_diso M0.2.1.noMissing hM'' D2, Cor26.faceCount_kmap hg hM'',
    Cor26.faceTypes_runSteps]

theorem facesIn_iff {𝒥 : Set Step} (h𝒥 : Step.east ∈ 𝒥) {n ℓ r : ℕ} (w : List Step)
    (c : Mnlr n ℓ r) (hK : KReps (runSteps w) c) :
    FacesIn 𝒥 c ↔ ∀ s ∈ w, s ∈ 𝒥 := by
  constructor
  · intro hF s hs
    cases s with
    | east => exact h𝒥
    | face x y =>
      obtain ⟨M0, h0, -⟩ := id hK
      have hmem : ((y + 1 : ℕ), (x + 1 : ℕ)) ∈ (Cor26.facePairs w).map Cor26.pairNat :=
        List.mem_map.mpr ⟨(y.succPNat, x.succPNat), mem_facePairs.mpr ⟨x, y, hs, rfl⟩, rfl⟩
      have hne : faceCount M0.1 M0.2.1.noMissing (y + 1) (x + 1) ≠ 0 := by
        rw [faceCount_eq_count w c hK M0 h0]
        exact (List.count_pos_iff.mpr hmem).ne'
      obtain ⟨x', y', hJ, ha, hb⟩ := hF M0 h0 _ _ hne
      have e1 : y' = y := by omega
      have e2 : x' = x := by omega
      subst e1 e2
      exact hJ
  · intro hw M' hM' a b hne
    rw [faceCount_eq_count w c hK M' hM'] at hne
    have hmem : (a, b) ∈ (Cor26.facePairs w).map Cor26.pairNat :=
      List.count_pos_iff.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨p, hp, hpab⟩ := List.mem_map.mp hmem
    obtain ⟨x, y, hxy, rfl⟩ := mem_facePairs.mp hp
    refine ⟨x, y, hw _ hxy, ?_, ?_⟩
    · have := congrArg Prod.fst hpab; simpa [Cor26.pairNat] using this.symm
    · have := congrArg Prod.snd hpab; simpa [Cor26.pairNat] using this.symm

/-- Reindexing `ℕ × ℕ ≃ ℕ+ × ℕ+`, `(x, y) ↦ (y + 1, x + 1)`. -/
def typeEquiv : ℕ × ℕ ≃ ℕ+ × ℕ+ where
  toFun p := (p.2.succPNat, p.1.succPNat)
  invFun q := ((q.2 : ℕ) - 1, (q.1 : ℕ) - 1)
  left_inv p := by simp
  right_inv q := by
    exact Prod.ext (PNat.succPNat_natPred q.1) (PNat.succPNat_natPred q.2)

theorem weightRepJ_eq_weightRep (ω : ℕ+ → ℕ+ → ℝ≥0) (𝒥 : Set Step) {n ℓ r : ℕ} (M : Rep n ℓ r)
    (hF : FacesIn 𝒥 (Quotient.mk (isoSetoid n ℓ r) M)) :
    weightRepJ ω 𝒥 M = weightRep ω M := by
  classical
  unfold weightRepJ weightRep
  rw [← finprod_comp_equiv typeEquiv]
  refine finprod_congr fun p => ?_
  rw [finprod_eq_if]
  split_ifs with h
  · rfl
  · have : faceCount M.1 M.2.1.noMissing (p.2 + 1) (p.1 + 1) = 0 := by
      by_contra hne
      obtain ⟨x, y, hJ, ha, hb⟩ := hF M rfl _ _ hne
      have e1 : y = p.2 := by omega
      have e2 : x = p.1 := by omega
      subst e1 e2
      exact h hJ
    simp [typeEquiv, this]

theorem lemma_3_5_proof (W : Weights) (𝒥 : Set Step) (h𝒥 : Step.east ∈ 𝒥) (n ℓ r : ℕ)
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) :
    ((∀ w : ConeWalk n ℓ r, (∀ s ∈ w.1, s ∈ 𝒥) →
        ∃! c : Mnlr n ℓ r, KReps (runSteps w.1) c ∧ FacesIn 𝒥 c) ∧
      (∀ c : Mnlr n ℓ r, FacesIn 𝒥 c →
        ∃! w : ConeWalk n ℓ r, (∀ s ∈ w.1, s ∈ 𝒥) ∧ KReps (runSteps w.1) c)) ∧
    (0 < W.lawZ (coneEvent n ℓ r ∩ {ξ | ∀ j : ℤ, 1 ≤ j → j ≤ (n : ℤ) - 1 → ξ j ∈ 𝒥}) →
      ∃ C : NNReal, 0 < C ∧ ∀ M : Rep n ℓ r, FacesIn 𝒥 (Quotient.mk (isoSetoid n ℓ r) M) →
        ProbabilityTheory.cond W.lawZ
            (coneEvent n ℓ r ∩ {ξ | ∀ j : ℤ, 1 ≤ j → j ≤ (n : ℤ) - 1 → ξ j ∈ 𝒥})
            {ξ | KReps (runSteps (walkPrefix ξ (n - 1))) (Quotient.mk (isoSetoid n ℓ r) M)} =
          (C : ENNReal)⁻¹ * (weightRepJ W.ω 𝒥 M : ENNReal)) :=
  by
  classical
  -- the event of `𝒥`-steps
  set Jev : Set (ℤ → Step) := {ξ | ∀ j : ℤ, 1 ≤ j → j ≤ (n : ℤ) - 1 → ξ j ∈ 𝒥} with hJev
  have hJm : MeasurableSet Jev := by
    have : Jev = ⋂ j : ℤ, ⋂ (_ : 1 ≤ j), ⋂ (_ : j ≤ (n : ℤ) - 1), (fun ξ : ℤ → Step => ξ j) ⁻¹' 𝒥 := by
      ext ξ; simp [hJev]
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurable_pi_apply j (MeasurableSpace.measurableSet_top)
  have hfin := Cor26.finite_coneWalk (n := n) hℓ hr
  have hEm : MeasurableSet (coneEvent n ℓ r) := Cor26.measurableSet_coneEvent hn
  have hsub : ∀ w : ConeWalk n ℓ r, (∀ s ∈ w.1, s ∈ 𝒥) → Cor26.cyl w.1 ⊆ Jev := by
    intro w hw ξ hξ j hj1 hj2
    have h1 : walkPrefix ξ (n - 1) = w.1 := by
      have := hξ
      simp only [Cor26.cyl, Set.mem_ofPred_eq] at this
      rwa [Cor26.length_cone] at this
    apply hw
    rw [← h1]
    rw [Cor26.walkPrefix_eq_map]
    refine List.mem_map.mpr ⟨(j - 1).toNat, List.mem_range.mpr (show (j - 1).toNat < n - 1 by omega), ?_⟩
    show ξ (((j - 1).toNat : ℤ) + 1) = ξ j
    rw [show (((j - 1).toNat : ℕ) : ℤ) + 1 = j by omega]
  -- part 1: the walk/map correspondence
  have key : ∀ (w : ConeWalk n ℓ r) (c : Mnlr n ℓ r), KReps (runSteps w.1) c →
      (FacesIn 𝒥 c ↔ ∀ s ∈ w.1, s ∈ 𝒥) := fun w c hK => facesIn_iff h𝒥 w.1 c hK
  refine ⟨⟨fun w hw => ?_, fun c hc => ?_⟩, fun hpos => ?_⟩
  · refine ⟨Cor26.coneEquiv hℓ hr w, ⟨Cor26.kreps_coneEquiv hℓ hr w,
      (key w _ (Cor26.kreps_coneEquiv hℓ hr w)).mpr hw⟩, ?_⟩
    rintro c' ⟨hK', -⟩
    exact ((Cor26.kreps_iff_coneEquiv hℓ hr w c').mp hK').symm
  · refine ⟨(Cor26.coneEquiv hℓ hr).symm c, ⟨?_, ?_⟩, ?_⟩
    · have := Cor26.kreps_coneEquiv hℓ hr ((Cor26.coneEquiv hℓ hr).symm c)
      rw [Equiv.apply_symm_apply] at this
      exact (key _ c this).mp hc
    · have := Cor26.kreps_coneEquiv hℓ hr ((Cor26.coneEquiv hℓ hr).symm c)
      rwa [Equiv.apply_symm_apply] at this
    · rintro w' ⟨-, hK'⟩
      exact (Equiv.eq_symm_apply _).mpr ((Cor26.kreps_iff_coneEquiv hℓ hr w' c).mp hK')
  · -- part 2
    have : IsProbabilityMeasure W.lawZ := by unfold Weights.lawZ; infer_instance
    have hP0 : W.lawZ (coneEvent n ℓ r ∩ Jev) ≠ 0 := hpos.ne'
    have hPT : W.lawZ (coneEvent n ℓ r ∩ Jev) ≠ ⊤ := measure_ne_top _ _
    have hc0 : W.c ^ (n - 1) ≠ 0 := pow_ne_zero _ (BipolarBusemann.Internal.Walk.c_pos W).ne'
    have hcT : W.c ^ (n - 1) ≠ ⊤ := ENNReal.pow_ne_top (BipolarBusemann.Internal.Walk.c_ne_top W)
    refine ⟨(W.lawZ (coneEvent n ℓ r ∩ Jev) / W.c ^ (n - 1)).toNNReal, ?_, fun M hM => ?_⟩
    · rw [ENNReal.toNNReal_pos_iff]
      refine ⟨pos_iff_ne_zero.mpr ?_, ?_⟩
      · exact (ENNReal.div_pos_iff.mpr ⟨hP0, hcT⟩).ne'
      · exact ENNReal.div_lt_top hPT hc0 |>.ne |> fun h => lt_top_iff_ne_top.mpr h
    · obtain ⟨c, hcdef⟩ : ∃ c : Mnlr n ℓ r, c = Quotient.mk (isoSetoid n ℓ r) M := ⟨_, rfl⟩
      rw [← hcdef] at hM ⊢
      have hK : KReps (runSteps ((Cor26.coneEquiv hℓ hr).symm c).1) c := by
        exact (Cor26.kreps_iff_coneEquiv hℓ hr _ c).mpr (Equiv.apply_symm_apply _ c)
      have hwJ : ∀ s ∈ ((Cor26.coneEquiv hℓ hr).symm c).1, s ∈ 𝒥 := (key _ c hK).mp hM
      have hset : (coneEvent n ℓ r ∩ Jev) ∩ {ξ | KReps (runSteps (walkPrefix ξ (n - 1))) c} =
          Cor26.cyl ((Cor26.coneEquiv hℓ hr).symm c).1 := by
        rw [Set.inter_right_comm, Cor26.inter_coneEvent_eq_cyl hn hℓ hr c,
          Set.inter_eq_left.mpr (hsub _ hwJ)]
      rw [ProbabilityTheory.cond_apply (hEm.inter hJm), hset, Cor26.lawZ_cyl_cone W hℓ hr, Equiv.apply_symm_apply,
        ENNReal.coe_toNNReal (ENNReal.div_lt_top hPT hc0).ne,
        ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inr hPT) (Or.inr hP0), inv_inv, weightRepJ_eq_weightRep W.ω 𝒥 M (hcdef ▸ hM)]
      have hw : weight W.ω c = weightRep W.ω M := by rw [hcdef]; rfl
      rw [hw]
      ring

end BipolarUniversality.Lemma35
