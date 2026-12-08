/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.Prop46K
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step_vec
public import BipolarUniversality.Frozen.Defs.EEvent
import BipolarBusemann.Internal.Section4.BdDictZ
import BipolarBusemann.Internal.Section4.Prop18YZ

/-!
# Proposition 4.6 (proof)

Conditional independence of `A = Y(0) - Y(J)`, `B = Y(J) - X(-1)`, `C = Y₁(0) - Y₁(1)` under
`cond W.lawZ (EEvent k i j)`, with the stated laws.  The given measurable versions `X, Y, Y₁` are almost
surely the canonical `busLim`, `busLimY`, `busLimZ` (`ae_X_eq`, `ae_Y_eq`, `ae_Y₁_eq`, by uniqueness of Busemann
functions); `A, B, C` are the quantities `Afun, Bfun, Cfun` almost surely (on `E` for `B`), and the
factorisation `lawZ_K` (`Prop46K`) gives all independence statements and laws.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver
  BipolarBusemann.Infrastructure.Walk BipolarBusemann.Internal.Walk MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem ae_X_eq (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, X ξ k = busLim xdp (shiftSeq ξ 0) k := by
  filter_upwards [hBX, ae_east_admissible W] with ξ hB hadm k
  obtain ⟨u, hu, hU⟩ := hB
  have hu' : ∀ k, xk (shiftSeq ξ 0) k = some (hpNat (u k)) := fun k => hu k (Set.mem_univ k)
  have := busAlong_eq_of_isBusemann (hadm u hu') hU ⟨k, Set.mem_univ k⟩
  unfold busLim
  rw [hu' k, hu' 0]
  exact this

theorem ae_Y_eq (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ, Y ξ k = busLimY xdp (shiftSeq ξ 0) k := by
  filter_upwards [hBY, ae_east_admissible_tails W, ae_y_vtx W] with ξ hB hadm hy k
  obtain ⟨u, hu, hU⟩ := hB
  have hadm' : Admissible (Set.Ici (0 : ℤ)) u (seqOf (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0))) := by
    refine hadm _ u fun k hk => ?_
    obtain ⟨w, hw, -, m, hm⟩ := hy.2 k.toNat
    have := (hu k hk).symm.trans hw
    exact ⟨m, (Option.some.inj this).trans hm⟩
  have hk : (k : ℤ) ∈ Set.Ici (0 : ℤ) := Set.mem_Ici.2 (by positivity)
  have := busAlong_eq_of_isBusemann hadm' hU ⟨(k : ℤ), hk⟩
  have h1 := hu (k : ℤ) hk
  have h0 := hu 0 (Set.mem_Ici.2 le_rfl)
  unfold busLimY
  simp only [Int.toNat_natCast, Int.toNat_zero] at h1 h0 this
  rw [h1, h0]
  exact this

theorem ae_Y₁_eq (W : Weights) (xdp : XDPKind) (Y₁ : (ℤ → Step) → ℕ → ℤ)
    (hBZ : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat) (fun k => Y₁ ξ k.1.toNat)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ, Y₁ ξ k = busLimZ xdp (shiftSeq ξ 0) k := by
  filter_upwards [hBZ, ae_east_admissible_tails W, ae_zVtx_isSome W] with ξ hB hadm hz k
  obtain ⟨u, hu, hU⟩ := hB
  have hadm' : Admissible (Set.Ici (0 : ℤ)) u (seqOf (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0))) := by
    refine hadm _ u fun k hk => ?_
    obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 (hz (k.toNat + 1))
    exact zVtx_tail_of_succ (hu k hk) hw'
  have hk : (k : ℤ) ∈ Set.Ici (0 : ℤ) := Set.mem_Ici.2 (by positivity)
  have := busAlong_eq_of_isBusemann hadm' hU ⟨(k : ℤ), hk⟩
  have h1 := hu (k : ℤ) hk
  have h0 := hu 0 (Set.mem_Ici.2 le_rfl)
  unfold busLimZ
  simp only [Int.toNat_natCast, Int.toNat_zero] at h1 h0 this
  rw [h1, h0]
  exact this

theorem ae_cond_of_ae_imp {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω) {s : Set Ω}
    (hs : MeasurableSet s) {P : Ω → Prop} (h : ∀ᵐ ω ∂μ, ω ∈ s → P ω) :
    ∀ᵐ ω ∂(ProbabilityTheory.cond μ s), P ω := by
  unfold ProbabilityTheory.cond
  refine Measure.ae_smul_measure ?_ _
  rw [ae_restrict_iff' hs]
  exact h

theorem iIndepFun_fin3 {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g h : Ω → ℤ}
    (H : ∀ SA SB SC : Set ℤ, μ (f ⁻¹' SA ∩ g ⁻¹' SB ∩ h ⁻¹' SC) =
      μ (f ⁻¹' SA) * μ (g ⁻¹' SB) * μ (h ⁻¹' SC)) : iIndepFun ![f, g, h] μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  classical
  set sets' : Fin 3 → Set ℤ := fun i => if i ∈ S then sets i else Set.univ with hsets'
  have h1 : (⋂ i ∈ S, ![f, g, h] i ⁻¹' sets i) =
      ![f, g, h] 0 ⁻¹' sets' 0 ∩ ![f, g, h] 1 ⁻¹' sets' 1 ∩ ![f, g, h] 2 ⁻¹' sets' 2 := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff, hsets']
    constructor
    · intro hω
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> split_ifs with hi <;> first | exact hω _ hi | simp
    · rintro ⟨⟨h0, h1⟩, h2⟩ i hi
      match i, hi with
      | 0, hi => simpa [hi] using h0
      | 1, hi => simpa [hi] using h1
      | 2, hi => simpa [hi] using h2
  have h2 : ∏ i ∈ S, μ (![f, g, h] i ⁻¹' sets i) =
      μ (![f, g, h] 0 ⁻¹' sets' 0) * μ (![f, g, h] 1 ⁻¹' sets' 1) * μ (![f, g, h] 2 ⁻¹' sets' 2) := by
    calc ∏ i ∈ S, μ (![f, g, h] i ⁻¹' sets i) = ∏ i ∈ S, μ (![f, g, h] i ⁻¹' sets' i) :=
          Finset.prod_congr rfl fun i hi => by simp [hsets', hi]
      _ = ∏ i, μ (![f, g, h] i ⁻¹' sets' i) :=
          Finset.prod_subset (Finset.subset_univ S) fun i _ hi => by simp [hsets', hi]
      _ = _ := Fin.prod_univ_three (fun i => μ (![f, g, h] i ⁻¹' sets' i))
  rw [h1, h2]
  exact H _ _ _

theorem identDistrib_of_sets {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → ℤ} {g : Ω' → ℤ} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g ν) (h : ∀ S : Set ℤ, μ (f ⁻¹' S) = ν (g ⁻¹' S)) : IdentDistrib f g μ ν :=
  ⟨hf, hg, Measure.ext fun S hS => by
    rw [Measure.map_apply_of_aemeasurable hf hS, Measure.map_apply_of_aemeasurable hg hS]; exact h S⟩

theorem measure_preimage_congr_ae {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → ℤ}
    (h : f =ᵐ[μ] g) (S : Set ℤ) : μ (f ⁻¹' S) = μ (g ⁻¹' S) :=
  measure_congr (h.mono fun ω hω => by simp only [Set.mem_preimage, hω])

theorem busLimY_zero (X : XDPKind) (ζ : ℕ → Step) : busLimY X ζ 0 = 0 := by
  unfold busLimY; exact busAlong_self _ _ _ _


/-- Proposition 4.6. For `i ≥ k ≥ 1`, `j ≥ 0` with `ν(-i,j) > 0`, under `W.lawZ` conditioned on `E^k_{ij}` the increments
`𝒴(0) - 𝒴(i+1-k)`, `𝒴(i+1-k) - 𝒳(-1)`, `𝒴_{-1}(0) - 𝒴_{-1}(1)` are jointly independent and have the laws of
`𝒴'(0) - 𝒴'(i+1-k)`, `𝒳'(j+1) - 𝒳'(0)`, `𝒴''(0) - 𝒴''(1)` respectively (the unconditional laws of the same functions). -/
theorem prop_4_6_proof (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (Y₁ : (ℤ → Step) → ℕ → ℤ) (hY₁ : Measurable Y₁)
    (hBZ : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat) (fun k => Y₁ ξ k.1.toNat))
    (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i) (hν : 0 < W.nuMass (Step.face i j)) :
    iIndepFun ![fun ξ => Y ξ 0 - Y ξ (i + 1 - k), fun ξ => Y ξ (i + 1 - k) - X ξ (-1),
        fun ξ => Y₁ ξ 0 - Y₁ ξ 1] (cond W.lawZ (EEvent k i j)) ∧
    IdentDistrib (fun ξ => Y ξ 0 - Y ξ (i + 1 - k)) (fun ξ => Y ξ 0 - Y ξ (i + 1 - k))
      (cond W.lawZ (EEvent k i j)) W.lawZ ∧
    IdentDistrib (fun ξ => Y ξ (i + 1 - k) - X ξ (-1)) (fun ξ => X ξ (j + 1) - X ξ 0)
      (cond W.lawZ (EEvent k i j)) W.lawZ ∧
    IdentDistrib (fun ξ => Y₁ ξ 0 - Y₁ ξ 1) (fun ξ => Y ξ 0 - Y ξ 1)
      (cond W.lawZ (EEvent k i j)) W.lawZ :=
  by
  have hE := measurableSet_EEvent k i j hk hki
  have : IsProbabilityMeasure W.lawZ :=
    show IsProbabilityMeasure (Measure.infinitePi _) from inferInstance
  have hpos : W.lawZ (EEvent k i j) ≠ 0 := by
    rw [prop_4_5_proof W k i j hk hki]
    refine ENNReal.div_ne_zero.2 ⟨hν.ne', ?_⟩
    rw [nuMass_east]
    exact c_ne_top W
  have : IsProbabilityMeasure (cond W.lawZ (EEvent k i j)) := cond_isProbabilityMeasure hpos
  set μE := cond W.lawZ (EEvent k i j) with hμE
  set J := i + 1 - k with hJ
  have hXe := ae_X_eq W xdp X hBX
  have hYe := ae_Y_eq W xdp Y hBY
  have hZe := ae_Y₁_eq W xdp Y₁ hBZ
  -- identification with the canonical objects
  have hf1 : ∀ᵐ ξ ∂W.lawZ, Y ξ 0 - Y ξ J = Afun xdp ξ J := by
    filter_upwards [hYe] with ξ h
    rw [h 0, h J, busLimY_zero, Afun_eq_neg_busLimY]; ring
  have hf2 : ∀ᵐ ξ ∂W.lawZ, ξ ∈ EEvent k i j → Y ξ J - X ξ (-1) = Bfun xdp ξ J := by
    filter_upwards [hYe, hXe, ae_Afun_entry W xdp] with ξ hy hx hA hξ
    obtain ⟨n, -, hsum, -⟩ := hA k i j hk hki hξ
    rw [hy J, hx (-1), Afun_eq_neg_busLimY] at *
    linarith
  have hf3 : ∀ᵐ ξ ∂W.lawZ, Y₁ ξ 0 - Y₁ ξ 1 = Cfun xdp ξ := by
    filter_upwards [hZe] with ξ h
    rw [h 0, h 1]; rfl
  have hf1' : ∀ᵐ ξ ∂μE, Y ξ 0 - Y ξ J = Afun xdp ξ J :=
    ae_cond_of_ae_imp W.lawZ hE (hf1.mono fun ξ h _ => h)
  have hf2' : ∀ᵐ ξ ∂μE, Y ξ J - X ξ (-1) = Bfun xdp ξ J :=
    ae_cond_of_ae_imp W.lawZ hE hf2
  have hf3' : ∀ᵐ ξ ∂μE, Y₁ ξ 0 - Y₁ ξ 1 = Cfun xdp ξ :=
    ae_cond_of_ae_imp W.lawZ hE (hf3.mono fun ξ h _ => h)
  -- factorisation under the conditional law
  have hcondK : ∀ SA SB SC : Set ℤ,
      μE ((fun ξ => Afun xdp ξ J) ⁻¹' SA ∩ (fun ξ => Bfun xdp ξ J) ⁻¹' SB ∩ (fun ξ => Cfun xdp ξ) ⁻¹' SC) =
        μE ((fun ξ => Afun xdp ξ J) ⁻¹' SA) * W.lawZ {ξ | busLim xdp (shiftSeq ξ 0) ((j + 1 : ℕ) : ℤ) ∈ SB} *
          W.lawZ {ξ | -busLimY xdp (shiftSeq ξ 0) 1 ∈ SC} := by
    intro SA SB SC
    rw [hμE, cond_apply hE, cond_apply hE]
    have e1 : EEvent k i j ∩ ((fun ξ => Afun xdp ξ J) ⁻¹' SA ∩ (fun ξ => Bfun xdp ξ J) ⁻¹' SB ∩ (fun ξ => Cfun xdp ξ) ⁻¹' SC) =
        {ξ | ξ ∈ EEvent k i j ∧ Afun xdp ξ J ∈ SA ∧ Bfun xdp ξ J ∈ SB ∧ Cfun xdp ξ ∈ SC} := by
      ext ξ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]; tauto
    have e2 : EEvent k i j ∩ ((fun ξ => Afun xdp ξ J) ⁻¹' SA) =
        {ξ | ξ ∈ EEvent k i j ∧ Afun xdp ξ J ∈ SA} := by
      ext ξ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [e1, e2, lawZ_K W xdp k i j hk hki SA SB SC]
    ring
  have hμB : ∀ SB : Set ℤ, μE ((fun ξ => Bfun xdp ξ J) ⁻¹' SB) =
      W.lawZ {ξ | busLim xdp (shiftSeq ξ 0) ((j + 1 : ℕ) : ℤ) ∈ SB} := by
    intro SB
    have := hcondK Set.univ SB Set.univ
    simpa using this
  have hμC : ∀ SC : Set ℤ, μE ((fun ξ => Cfun xdp ξ) ⁻¹' SC) =
      W.lawZ {ξ | -busLimY xdp (shiftSeq ξ 0) 1 ∈ SC} := by
    intro SC
    have := hcondK Set.univ Set.univ SC
    simpa using this
  have hμA : ∀ SA : Set ℤ, μE ((fun ξ => Afun xdp ξ J) ⁻¹' SA) =
      W.lawZ {ξ | -busLimY xdp (shiftSeq ξ 0) J ∈ SA} := fun SA =>
    cond_Afun_eq W xdp k i j hk hki hpos SA
  have hind : iIndepFun ![fun ξ => Afun xdp ξ J, fun ξ => Bfun xdp ξ J, fun ξ => Cfun xdp ξ] μE :=
    iIndepFun_fin3 fun SA SB SC => by
      rw [hcondK, hμB, hμC]
  have hmY0 : Measurable fun ξ => Y ξ 0 := (measurable_pi_apply 0).comp hY
  have hmYJ : Measurable fun ξ => Y ξ J := (measurable_pi_apply J).comp hY
  have hmY1 : Measurable fun ξ => Y₁ ξ 0 - Y₁ ξ 1 :=
    ((measurable_pi_apply 0).comp hY₁).sub ((measurable_pi_apply 1).comp hY₁)
  have hmX : ∀ m : ℤ, Measurable fun ξ => X ξ m := fun m => (measurable_pi_apply m).comp hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hind.congr (fun i => ?_)
    fin_cases i
    · exact hf1'.mono fun ξ h => h.symm
    · exact hf2'.mono fun ξ h => h.symm
    · exact hf3'.mono fun ξ h => h.symm
  · refine identDistrib_of_sets (hmY0.sub hmYJ).aemeasurable (hmY0.sub hmYJ).aemeasurable fun S => ?_
    have hfa : (fun ξ => Y ξ 0 - Y ξ J) =ᵐ[W.lawZ] fun ξ => -busLimY xdp (shiftSeq ξ 0) J :=
      hf1.mono fun ξ h => by beta_reduce; rw [h, Afun_eq_neg_busLimY]
    rw [measure_preimage_congr_ae hf1' S, hμA S, measure_preimage_congr_ae hfa S]
    rfl
  · refine identDistrib_of_sets (hmYJ.sub (hmX (-1))).aemeasurable
      ((hmX _).sub (hmX 0)).aemeasurable fun S => ?_
    have hfb : (fun ξ => X ξ ((j : ℤ) + 1) - X ξ 0) =ᵐ[W.lawZ]
        fun ξ => busLim xdp (shiftSeq ξ 0) ((j + 1 : ℕ) : ℤ) :=
      hXe.mono fun ξ h => by beta_reduce; rw [h, h 0, busLim_zero]; push_cast; ring
    rw [measure_preimage_congr_ae hf2' S, hμB S, measure_preimage_congr_ae hfb S]
    rfl
  · refine identDistrib_of_sets hmY1.aemeasurable
      ((hmY0.sub ((measurable_pi_apply 1).comp hY))).aemeasurable fun S => ?_
    have hfc : (fun ξ => Y ξ 0 - Y ξ 1) =ᵐ[W.lawZ] fun ξ => -busLimY xdp (shiftSeq ξ 0) 1 :=
      hYe.mono fun ξ h => by beta_reduce; rw [h 0, h 1, busLimY_zero]; ring
    rw [measure_preimage_congr_ae hf3' S, hμC S, measure_preimage_congr_ae hfc S]
    rfl

end BipolarUniversality.FuncEq

end
