module

public import BipolarUniversality.Internal.Sec6.ZeroMean
public import BipolarUniversality.Internal.Sec6.ZeroMeanSLLN
public import BipolarUniversality.Internal.Sec6.Prop23
public import BipolarUniversality.Frozen.Anchors.prop_1_7_i
public import BipolarUniversality.Frozen.Anchors.prop_1_7_ii
public import BipolarUniversality.Frozen.Anchors.prop_4_2_i
public import BipolarUniversality.Frozen.Anchors.prop_4_2_ii

/-!
# Lemma 6.3 for the SDP Busemann functions, conditional on "infinitely often negative"

Source: `paper.txt:L3622-L3672` (Lemma 6.3), PDF p. 57.

`zero_means_of_infinitely_neg`: for measurable versions `X` (along `{x_k}`) and `Y` (along `{y_k}`) of the SDP
Busemann functions, if almost surely `𝒳(k) < 0` for infinitely many `k ∈ ℕ` and `𝒴(k) < 0` for infinitely
many `k ∈ ℕ`, then the increments `𝒳(1) - 𝒳(0)` and `𝒴(1) - 𝒴(0)` are integrable with mean zero.  The
hypotheses are exactly the conclusions of the map-side argument of the paper (via [BGW26a, Proposition 3.3]).
The increments are i.i.d. (sealed Props 1.7 (i), (ii), 4.2 (i), (ii)), `≥ -1` (Props 1.7 (iii), 4.2 (iii)),
so `integrable_mean_nonpos_of_infinitely_neg` gives integrability and `E ≤ 0`; the functional equation
(`rel61_of_weights`) with `zero_means_of_rel61` forces the mean to be `0`.
-/

@[expose] public section

namespace BipolarUniversality.Sec6

open BipolarBusemann MeasureTheory ProbabilityTheory Filter Topology Finset Function
open BipolarUniversality.CharFun BipolarUniversality.Sec6Aux BipolarUniversality.Sec5

variable {W : Weights}

theorem integrable_mean_nonpos_X {X : (ℤ → Step) → ℤ → ℤ} (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (hneg : ∀ᵐ ξ ∂W.lawZ, ∃ᶠ k : ℕ in atTop, X ξ (k : ℤ) < 0) :
    Integrable (fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) W.lawZ ∧
      ∫ ξ, ((X ξ 1 - X ξ 0 : ℤ) : ℝ) ∂W.lawZ ≤ 0 := by
  set D : ℕ → (ℤ → Step) → ℝ := fun i ξ => ((X ξ ((i : ℤ) + 1) - X ξ (i : ℤ) : ℤ) : ℝ) with hD
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  have hsub : ∀ i : ℕ, ∀ ξ, X ξ ((i : ℤ) + 1) - X ξ (i : ℤ) =
      X ξ (((i + 1 : ℕ) : ℤ)) - X ξ (((i + 1 : ℕ) : ℤ) - 1) := fun i ξ => by push_cast; ring_nf
  have hF : ∀ i : ℕ, D i = fun ξ => (((fun z : ℤ => (z : ℝ)) ∘ (fun ξ : ℤ → Step =>
      X ξ (((i + 1 : ℕ) : ℤ)) - X ξ (((i + 1 : ℕ) : ℤ) - 1))) ξ) := fun i => by
    funext ξ; simp only [hD, Function.comp, hsub i ξ]
  have hm : ∀ i, Measurable (D i) := fun i =>
    hcast.comp (((measurable_pi_apply _).comp hX).sub ((measurable_pi_apply _).comp hX))
  have hge : ∀ i, ∀ᵐ ξ ∂W.lawZ, -1 ≤ D i ξ := by
    intro i
    filter_upwards [prop_1_7_iii W XDPKind.sdp X hX hBX] with ξ h
    have := (h ((i : ℤ) + 1) (by omega)).2 rfl
    simp only [hD]
    have h2 : (-1 : ℤ) ≤ X ξ ((i : ℤ) + 1) - X ξ (i : ℤ) := by simpa using this
    exact_mod_cast h2
  have hind := prop_1_7_i W XDPKind.sdp X hX hBX
  have hindep : Pairwise ((· ⟂ᵢ[W.lawZ] ·) on D) := by
    intro i j hij
    show IndepFun (D i) (D j) W.lawZ
    rw [hF i, hF j]
    have := hind.indepFun (i := ((i + 1 : ℕ) : ℤ)) (j := ((j + 1 : ℕ) : ℤ)) (by omega)
    exact this.comp hcast hcast
  have hid := (prop_1_7_ii W XDPKind.sdp X hX hBX).1
  have hident : ∀ i, IdentDistrib (D i) (D 0) W.lawZ W.lawZ := by
    intro i
    have h1 := (hid ((i + 1 : ℕ) : ℤ) (by omega)).comp hcast
    have h0 : D 0 = (fun z : ℤ => (z : ℝ)) ∘ fun ξ => X ξ 1 - X ξ 0 := by
      funext ξ; simp [hD]
    rw [h0, hF i]
    exact h1
  have hneg' : ∀ᵐ ξ ∂W.lawZ, ∃ᶠ n in atTop, ∑ i ∈ range n, D i ξ < 0 := by
    filter_upwards [hneg, X_zero_aeS hBX] with ξ h1 h0
    refine h1.mono fun n hn => ?_
    have : ∑ i ∈ range n, D i ξ = ((X ξ (n : ℤ) - X ξ 0 : ℤ) : ℝ) := by
      simp only [hD]
      rw [← Int.cast_sum]
      congr 1
      have := Finset.sum_range_sub (fun i : ℕ => X ξ (i : ℤ)) n
      simpa using this
    rw [this, h0]
    exact_mod_cast (by simpa using hn)
  have := integrable_mean_nonpos_of_infinitely_neg D hm hge hindep hident hneg'
  have h0 : D 0 = fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ) := by funext ξ; simp [hD]
  rwa [h0] at this

theorem integrable_mean_nonpos_Y {Y : (ℤ → Step) → ℕ → ℤ} (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (hneg : ∀ᵐ ξ ∂W.lawZ, ∃ᶠ k : ℕ in atTop, Y ξ k < 0) :
    Integrable (fun ξ => ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ)) W.lawZ ∧
      ∫ ξ, ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ) ∂W.lawZ ≤ 0 := by
  set D : ℕ → (ℤ → Step) → ℝ := fun i ξ => ((Y ξ (i + 1) - Y ξ i : ℤ) : ℝ) with hD
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  have hF : ∀ i : ℕ, D i = fun ξ => (((fun z : ℤ => (z : ℝ)) ∘ (fun ξ : ℤ → Step =>
      Y ξ (i.succPNat : ℕ) - Y ξ ((i.succPNat : ℕ) - 1))) ξ) := fun i => by
    funext ξ; simp [hD]
  have hm : ∀ i, Measurable (D i) := fun i =>
    hcast.comp (((measurable_pi_apply _).comp hY).sub ((measurable_pi_apply _).comp hY))
  have hge : ∀ i, ∀ᵐ ξ ∂W.lawZ, -1 ≤ D i ξ := by
    intro i
    filter_upwards [prop_4_2_iii W XDPKind.sdp Y hY hBY] with ξ h
    have := (h i.succPNat).2 rfl
    have h2 : (-1 : ℤ) ≤ Y ξ (i + 1) - Y ξ i := by simpa using this
    simp only [hD]
    exact_mod_cast h2
  have hind := prop_4_2_i W XDPKind.sdp Y hY hBY
  have hindep : Pairwise ((· ⟂ᵢ[W.lawZ] ·) on D) := by
    intro i j hij
    show IndepFun (D i) (D j) W.lawZ
    rw [hF i, hF j]
    have := hind.indepFun (i := i.succPNat) (j := j.succPNat) (by simpa using hij)
    exact this.comp hcast hcast
  have hid := prop_4_2_ii W XDPKind.sdp Y hY hBY
  have hident : ∀ i, IdentDistrib (D i) (D 0) W.lawZ W.lawZ := by
    intro i
    have h1 := (hid i.succPNat).comp hcast
    have h0 : D 0 = (fun z : ℤ => (z : ℝ)) ∘ fun ξ => Y ξ 1 - Y ξ 0 := by
      funext ξ; simp [hD]
    rw [h0, hF i]
    exact h1
  have hneg' : ∀ᵐ ξ ∂W.lawZ, ∃ᶠ n in atTop, ∑ i ∈ range n, D i ξ < 0 := by
    filter_upwards [hneg, Y_zero_aeS hBY] with ξ h1 h0
    refine h1.mono fun n hn => ?_
    have : ∑ i ∈ range n, D i ξ = ((Y ξ n - Y ξ 0 : ℤ) : ℝ) := by
      simp only [hD]
      rw [← Int.cast_sum]
      congr 1
      simpa using Finset.sum_range_sub (fun i : ℕ => Y ξ i) n
    rw [this, h0]
    exact_mod_cast (by simpa using hn)
  have := integrable_mean_nonpos_of_infinitely_neg D hm hge hindep hident hneg'
  have h0 : D 0 = fun ξ => ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ) := by funext ξ; simp [hD]
  rwa [h0] at this

/-- **Lemma 6.3** (zero means), conditional on the map-side statement of the paper (the Busemann functions
are negative infinitely often).  The conclusion is exactly the four extra hypotheses of
`prop_2_3_of_zero_means`. -/
theorem zero_means_of_infinitely_neg {X : (ℤ → Step) → ℤ → ℤ} (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    {Y : (ℤ → Step) → ℕ → ℤ} (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (hnegX : ∀ᵐ ξ ∂W.lawZ, ∃ᶠ k : ℕ in atTop, X ξ (k : ℤ) < 0)
    (hnegY : ∀ᵐ ξ ∂W.lawZ, ∃ᶠ k : ℕ in atTop, Y ξ k < 0) :
    Integrable (fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) W.lawZ ∧
    ∫ ξ, ((X ξ 1 - X ξ 0 : ℤ) : ℝ) ∂W.lawZ = 0 ∧
    Integrable (fun ξ => ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ)) W.lawZ ∧
    ∫ ξ, ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ) ∂W.lawZ = 0 := by
  obtain ⟨hXint, -⟩ := integrable_mean_nonpos_X hX hBX hnegX
  obtain ⟨hYint, -⟩ := integrable_mean_nonpos_Y hY hBY hnegY
  have hGs := hasSum_mean_pmfPos (P := W.lawZ) (measurable_incrXS hX) hXint
  have hHs := hasSum_mean_pmfPos (P := W.lawZ) (measurable_incrYS hY) hYint
  have h61 := rel61_of_weights W X hX hBX Y hY hBY
  obtain ⟨hG, hH⟩ := zero_means_of_rel61 (BipolarBusemann.Internal.Walk.sigmaL_pos W)
    (BipolarBusemann.Internal.Walk.sigmaR_pos W) (BipolarUniversality.Params.neg_one_lt_rho W)
    (BipolarUniversality.Params.rho_lt_zero W) (etaOf_pos W)
    (qGOfS_nonneg (W := W) (X := X)) (hasSum_qGOfS hX) (qGOfS_two_pos hX hBX)
    (hGs.summable.abs.congr fun k => by
      rw [abs_mul, abs_of_nonneg (pmfPos_nonneg (P := W.lawZ) k)]; rfl)
    (qHOfS_nonneg (W := W) (Y := Y)) (hasSum_qHOfS hY) (qHOfS_two_pos hY hBY)
    (hHs.summable.abs.congr fun k => by
      rw [abs_mul, abs_of_nonneg (pmfPos_nonneg (P := W.lawZ) k)]; rfl)
    h61
  refine ⟨hXint, ?_, hYint, ?_⟩
  · rw [← hGs.tsum_eq]; exact hG
  · rw [← hHs.tsum_eq]; exact hH

end BipolarUniversality.Sec6
