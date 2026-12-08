module

public import Mathlib
public import BipolarUniversality.Internal.Sec6.VbLevels
public import BipolarUniversality.Internal.Sec6.VbDecomp
public import BipolarUniversality.Internal.Sec5.Thm19vaMoments
import BipolarUniversality.Frozen.Anchors.prop_4_2_exists_y

/-!
# Theorem 1.9 (vb), last sentence: the SDP increments are centered

`paper.txt:L4540-L4569`.  `centered_core`: `X(0) - X(-1)` is integrable with mean zero.  By the mixture formula
`map_decomp_sdp` its law is `∑ₜ w_t · law(-Y(a_t) + X'(b_t))`, and `E|S_b| ≤ b E|D|` (`levels_X_sdp`,
`levels_Y_sdp`) together with `∑ w_t (a_t + b_t) < ∞` (`Sec5.eWeight_real_tsum_a`, `_b`) gives integrability
(`integrable_sum_smul`); the mean is `∑ w_t (E X(b_t) - E Y(a_t)) = 0`.
-/

@[expose] public section

open BipolarBusemann MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology ENNReal

namespace BipolarUniversality.Sec6

open BipolarUniversality.Sec5

theorem integrable_sum_smul {α ι : Type*} [MeasurableSpace α] [Countable ι] (w : ι → ℝ≥0∞)
    (hw : ∀ i, w i ≠ ⊤) (μ : ι → Measure α) (f : α → ℝ) (hf : ∀ i, Integrable f (μ i))
    (hs : Summable fun i => (w i).toReal * ∫ x, ‖f x‖ ∂μ i) :
    Integrable f (Measure.sum fun i => w i • μ i) ∧
      ∫ x, f x ∂(Measure.sum fun i => w i • μ i) = ∑' i, (w i).toReal * ∫ x, f x ∂μ i := by
  have hint : Integrable f (Measure.sum fun i => w i • μ i) := by
    refine ⟨?_, ?_⟩
    · exact AEStronglyMeasurable.sum_measure fun i => (hf i).1.smul_measure _
    · unfold HasFiniteIntegral
      rw [lintegral_sum_measure]
      simp only [lintegral_smul_measure, smul_eq_mul]
      have : ∀ i, w i * ∫⁻ x, ‖f x‖ₑ ∂μ i = ENNReal.ofReal ((w i).toReal * ∫ x, ‖f x‖ ∂μ i) := by
        intro i
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hw i),
          ← ofReal_integral_norm_eq_lintegral_enorm (hf i)]
      simp only [this]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg ENNReal.toReal_nonneg
        (integral_nonneg fun _ => norm_nonneg _)) hs]
      exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_sum_measure hint]
  refine tsum_congr fun i => ?_
  rw [integral_smul_measure]
  rfl

section Core

variable (W : Weights)

theorem centered_core (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    Integrable (fun ξ => ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)) W.lawZ ∧
      ∫ ξ, ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) ∂W.lawZ = 0 := by
  have : IsProbabilityMeasure W.lawZ := inferInstance
  obtain ⟨hXint, hXmean, hYint, hYmean⟩ := zero_means W X hX hBX Y hY hBY
  obtain ⟨cS, hcS, hXt, hYt⟩ := tails_118 W X hX hBX Y hY hBY
  obtain ⟨hα1, hα2⟩ := alphaS_mem W
  have hLX := (levels_X_sdp W X hX hBX hα1 hα2 hXint hXmean hXt).2.2.2
  have hLY := (levels_Y_sdp W Y hY hBY hα1 hα2 hYint hYmean hYt).2.2.2
  set MX : ℝ := ∫ ξ, ‖((X ξ 1 : ℤ) : ℝ) - ((X ξ 0 : ℤ) : ℝ)‖ ∂W.lawZ with hMX
  set MY : ℝ := ∫ ξ, ‖((Y ξ 1 : ℤ) : ℝ) - ((Y ξ 0 : ℤ) : ℝ)‖ ∂W.lawZ with hMY
  have hMX0 : 0 ≤ MX := integral_nonneg fun _ => norm_nonneg _
  have hMY0 : 0 ≤ MY := integral_nonneg fun _ => norm_nonneg _
  have hmX : ∀ m : ℤ, Measurable fun ξ => X ξ m := fun m => (measurable_pi_apply m).comp hX
  have hmY : ∀ m : ℕ, Measurable fun ξ => Y ξ m := fun m => (measurable_pi_apply m).comp hY
  set G : EIdx → (ℤ → Step) × (ℤ → Step) → ℤ :=
    fun t p => -(Y p.1 t.a) + X p.2 (t.b : ℤ) with hG
  have hGm : ∀ t, Measurable (G t) := fun t =>
    ((hmY _).comp measurable_fst).neg.add ((hmX _).comp measurable_snd)
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  have hGc : ∀ (t : EIdx) (p : (ℤ → Step) × (ℤ → Step)),
      ((G t p : ℤ) : ℝ) = -((Y p.1 t.a : ℤ) : ℝ) + ((X p.2 (t.b : ℤ) : ℤ) : ℝ) := by
    intro t p; simp only [hG]; push_cast; ring
  have hGint : ∀ t, Integrable (fun p => ((G t p : ℤ) : ℝ)) (W.lawZ.prod W.lawZ) := by
    intro t
    simp only [hGc]
    exact ((hLY t.a).1.neg.comp_fst W.lawZ).add ((hLX t.b).1.comp_snd W.lawZ)
  set ν : EIdx → Measure ℤ := fun t => (W.lawZ.prod W.lawZ).map (G t) with hν
  have hfν : ∀ t, Integrable (fun z : ℤ => (z : ℝ)) (ν t) := fun t =>
    (integrable_map_measure hcast.aestronglyMeasurable (hGm t).aemeasurable).2 (hGint t)
  have hnorm : ∀ t, ∫ z, ‖(z : ℝ)‖ ∂ν t ≤ (t.a + t.b) * max MX MY := by
    intro t
    simp only [hν]
    rw [integral_map (hGm t).aemeasurable hcast.norm.aestronglyMeasurable]
    have h1 : ∫ p, ‖((G t p : ℤ) : ℝ)‖ ∂W.lawZ.prod W.lawZ ≤
        ∫ p, (‖((Y p.1 t.a : ℤ) : ℝ)‖ + ‖((X p.2 (t.b : ℤ) : ℤ) : ℝ)‖) ∂W.lawZ.prod W.lawZ := by
      refine integral_mono (hGint t).norm ?_ fun p => ?_
      · exact ((hLY t.a).1.norm.comp_fst W.lawZ).add ((hLX t.b).1.norm.comp_snd W.lawZ)
      · rw [hGc]
        exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
    have h2 : ∫ p, (‖((Y p.1 t.a : ℤ) : ℝ)‖ + ‖((X p.2 (t.b : ℤ) : ℤ) : ℝ)‖)
        ∂W.lawZ.prod W.lawZ = ∫ ξ, ‖((Y ξ t.a : ℤ) : ℝ)‖ ∂W.lawZ +
          ∫ ξ, ‖((X ξ (t.b : ℤ) : ℤ) : ℝ)‖ ∂W.lawZ := by
      rw [integral_add ((hLY t.a).1.norm.comp_fst W.lawZ) ((hLX t.b).1.norm.comp_snd W.lawZ),
        integral_fun_fst (fun ξ => ‖((Y ξ t.a : ℤ) : ℝ)‖),
        integral_fun_snd (fun ξ => ‖((X ξ (t.b : ℤ) : ℤ) : ℝ)‖)]
      simp
    have h3 := (hLY t.a).2.2
    have h4 := (hLX t.b).2.2
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ (t.a : ℝ) * MY + (t.b : ℝ) * MX := add_le_add h3 h4
      _ ≤ (t.a + t.b) * max MX MY := by
        have := mul_le_mul_of_nonneg_left (le_max_right MX MY) (Nat.cast_nonneg t.a : (0:ℝ) ≤ t.a)
        have := mul_le_mul_of_nonneg_left (le_max_left MX MY) (Nat.cast_nonneg t.b : (0:ℝ) ≤ t.b)
        nlinarith
  have hnorm0 : ∀ t, 0 ≤ ∫ z, ‖(z : ℝ)‖ ∂ν t := fun t => integral_nonneg fun _ => norm_nonneg _
  have hsa := eWeight_real_tsum_a W
  have hsb := eWeight_real_tsum_b W
  have hsum : Summable fun t : EIdx => (eWeight W t).toReal * ∫ z, ‖(z : ℝ)‖ ∂ν t := by
    have hb : Summable fun t : EIdx => (eWeight W t).toReal * ((t.a + t.b) * max MX MY) := by
      have := (hsa.1.add hsb.1).mul_right (max MX MY)
      refine this.congr fun t => ?_
      ring
    refine Summable.of_nonneg_of_le (fun t => mul_nonneg ENNReal.toReal_nonneg (hnorm0 t))
      (fun t => ?_) hb
    exact mul_le_mul_of_nonneg_left (hnorm t) ENNReal.toReal_nonneg
  have hmix := integrable_sum_smul (fun t => eWeight W t) (eWeight_ne_top W) ν
    (fun z : ℤ => (z : ℝ)) hfν hsum
  have hmapD : W.lawZ.map (fun ξ => X ξ 0 - X ξ (-1)) =
      Measure.sum fun t => eWeight W t • ν t := map_decomp_sdp W X hX hBX Y hY hBY
  have hDm : Measurable fun ξ => X ξ 0 - X ξ (-1) := (hmX 0).sub (hmX (-1))
  rw [← hmapD] at hmix
  refine ⟨?_, ?_⟩
  · exact (integrable_map_measure hcast.aestronglyMeasurable hDm.aemeasurable).1 hmix.1
  · have h := hmix.2
    rw [integral_map hDm.aemeasurable hcast.aestronglyMeasurable] at h
    have hz : ∀ t, ∫ z : ℤ, (z : ℝ) ∂ν t = 0 := by
      intro t
      simp only [hν]
      rw [integral_map (hGm t).aemeasurable hcast.aestronglyMeasurable]
      simp only [hGc]
      have hi1 : Integrable (fun p : (ℤ → Step) × (ℤ → Step) => -((Y p.1 t.a : ℤ) : ℝ))
          (W.lawZ.prod W.lawZ) := (hLY t.a).1.neg.comp_fst W.lawZ
      have hi2 : Integrable (fun p : (ℤ → Step) × (ℤ → Step) => ((X p.2 (t.b : ℤ) : ℤ) : ℝ))
          (W.lawZ.prod W.lawZ) := (hLX t.b).1.comp_snd W.lawZ
      rw [integral_add hi1 hi2,
        integral_neg, integral_fun_fst (fun ξ => ((Y ξ t.a : ℤ) : ℝ)),
        integral_fun_snd (fun ξ => ((X ξ (t.b : ℤ) : ℤ) : ℝ)), (hLY t.a).2.1, (hLX t.b).2.1]
      simp
    simp only [hz, mul_zero, tsum_zero] at h
    exact h

end Core

/-- Theorem 1.9 (vb), last sentence, proved (binders and conclusion of the anchor
`BipolarUniversality.thm_1_9_vb_centered`). -/
theorem thm_1_9_vb_centered_proof (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    Integrable (fun ξ => ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)) W.lawZ ∧
    Integrable (fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) W.lawZ ∧
    ∫ ξ, ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) ∂W.lawZ = 0 ∧
    ∫ ξ, ((X ξ 1 - X ξ 0 : ℤ) : ℝ) ∂W.lawZ = 0 := by
  obtain ⟨-, Y, hY, hBY⟩ := prop_4_2_exists_y W XDPKind.sdp
  obtain ⟨h1, h2⟩ := centered_core W X hX hB Y hY hBY
  obtain ⟨h3, h4, -, -⟩ := zero_means W X hX hB Y hY hBY
  exact ⟨h1, h3, h2, h4⟩

end BipolarUniversality.Sec6
