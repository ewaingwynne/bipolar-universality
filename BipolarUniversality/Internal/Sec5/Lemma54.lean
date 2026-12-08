module

public import BipolarUniversality.Internal.Sec5.Prop52
public import BipolarUniversality.Internal.Sec5.ArgLemmas
public import BipolarUniversality.Internal.Sec5.EpsProps
public import BipolarUniversality.Infrastructure.CharFun.Lemma51

/-!
# Lemma 5.4 (one-sided form, abstract)

Source: `paper.txt:L2936-L2960`, PDF p. 47 (Lemma 5.4 and proof), with Proposition 5.2.

Let `qG, qH` be laws on `ℤ≥1` (`G(t) = lawChar qG t`, `H(t) = lawChar qH t`; `ε = lawDefect qG`,
`δ = lawDefect qH`) satisfying the Lemma 5.1 relation (5.5).  Then there are `λ ∈ {λ₊, λ₋}`, `r₁ > 0` and
constants such that for `0 < t < r₁`
`|arg ε(t) + arg δ(t) + arg λ| ≤ C₁ a(t)^η`, `|log (|ε|/|δ|) - log (σ_L/σ_R)| ≤ C₁ a(t)^η` and
`|δ(t)| ≤ K |ε(t)|`, where `a = |ε| + |δ|`: this is (5.21) (for `t > 0`; `t < 0` follows by conjugation
symmetry in `Sec5/Core.lean`).
-/

public section

open Complex Filter Topology Asymptotics
open BipolarUniversality.CharFun

namespace BipolarUniversality.Sec5

variable {σL σR ρ η : ℝ} {qG qH : ℤ → ℝ}

theorem lemma54_pos (hσL : 0 < σL) (hσR : 0 < σR) (hρ0 : -1 < ρ) (hρ1 : ρ < 0) (hη0 : 0 < η)
    (hG0 : ∀ k, 0 ≤ qG k) (hG1 : HasSum qG 1) (hGne : ∃ k l : ℤ, 0 < qG k ∧ 0 < qG l ∧ k ≠ l)
    (hH0 : ∀ k, 0 ≤ qH k) (hH1 : HasSum qH 1) (hHne : ∃ k l : ℤ, 0 < qH k ∧ 0 < qH l ∧ k ≠ l)
    (h51 : (fun t : ℝ => ((σR ^ 2 / 2 : ℝ) : ℂ) * (1 - (starRingEnd ℂ) (lawChar qG t)) ^ 2
        - ((ρ * σL * σR : ℝ) : ℂ) * ((1 - (starRingEnd ℂ) (lawChar qG t)) * lawDefect qH t)
        + ((σL ^ 2 / 2 : ℝ) : ℂ) * lawDefect qH t ^ 2)
      =o[𝓝[≠] (0 : ℝ)]
      fun t : ℝ => (‖1 - (starRingEnd ℂ) (lawChar qG t)‖ + ‖lawDefect qH t‖) ^ (2 + η)) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ lam : ℂ, (lam = lamPlus σL σR ρ ∨ lam = lamMinus σL σR ρ) ∧
      ∃ C₁ K : ℝ, 0 < C₁ ∧ 0 < K ∧ ∀ t ∈ Set.Ioo 0 r₁,
        lawDefect qG t ≠ 0 ∧ lawDefect qH t ≠ 0 ∧
        |(lawDefect qG t).arg + (lawDefect qH t).arg + lam.arg| ≤
          C₁ * (‖lawDefect qG t‖ + ‖lawDefect qH t‖) ^ η ∧
        |Real.log (‖lawDefect qG t‖ / ‖lawDefect qH t‖) - Real.log (σL / σR)| ≤
          C₁ * (‖lawDefect qG t‖ + ‖lawDefect qH t‖) ^ η ∧
        ‖lawDefect qH t‖ ≤ K * ‖lawDefect qG t‖ := by
  obtain ⟨rG, hrG, hzG⟩ := eps_ne_zero_real hG0 hG1 hGne
  obtain ⟨rH, hrH, hzH⟩ := eps_ne_zero_real hH0 hH1 hHne
  set r := min rG rH with hr
  have hrpos : 0 < r := lt_min hrG hrH
  have hGc := continuous_lawChar_real qG hG0 hG1
  have hHc := continuous_lawChar_real qH hH0 hH1
  set u : ℝ → ℂ := fun t => 1 - (starRingEnd ℂ) (lawChar qG t) with hu
  set v : ℝ → ℂ := fun t => lawDefect qH t with hv
  have huc : Continuous u := continuous_const.sub (Complex.continuous_conj.comp hGc)
  have hvc : Continuous v := by
    simp only [hv, lawDefect]; exact continuous_const.sub hHc
  have hu_eq : ∀ t : ℝ, u t = starRingEnd ℂ (lawDefect qG t) := by
    intro t; simp [hu, lawDefect]
  have hGt : ∀ t ∈ Set.Ioo (0 : ℝ) r, lawDefect qG t ≠ 0 := fun t ht =>
    hzG t (by rw [abs_of_pos ht.1]; exact ht.1) (by
      rw [abs_of_pos ht.1]; exact ht.2.trans_le (min_le_left _ _))
  have hHt : ∀ t ∈ Set.Ioo (0 : ℝ) r, lawDefect qH t ≠ 0 := fun t ht =>
    hzH t (by rw [abs_of_pos ht.1]; exact ht.1) (by
      rw [abs_of_pos ht.1]; exact ht.2.trans_le (min_le_right _ _))
  have hu0 : u 0 = 0 := by simp [hu, lawChar_zero qG hG1]
  have hv0 : v 0 = 0 := by simp [hv, lawDefect, lawChar_zero qH hH1]
  have hut : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have := huc.tendsto 0; rw [hu0] at this; exact this.mono_left nhdsWithin_le_nhds
  have hvt : Tendsto v (𝓝[>] 0) (𝓝 0) := by
    have := hvc.tendsto 0; rw [hv0] at this; exact this.mono_left nhdsWithin_le_nhds
  have h5 : (fun t : ℝ => ((σR ^ 2 / 2 : ℝ) : ℂ) * u t ^ 2 - ((ρ * σL * σR : ℝ) : ℂ) * (u t * v t)
        + ((σL ^ 2 / 2 : ℝ) : ℂ) * v t ^ 2) =o[𝓝[>] 0] fun t : ℝ => (‖u t‖ + ‖v t‖) ^ (2 + η) :=
    h51.mono (nhdsGT_le_nhdsNE 0)
  obtain ⟨lam, hlam, hlo⟩ := prop52_core hσL hσR hρ0 (by linarith) hη0 hrpos u v
    huc.continuousOn hvc.continuousOn (fun t ht => hHt t ht) hut hvt h5
  have hlam_im : lam.im ≠ 0 := by
    rcases hlam with rfl | rfl
    · exact (lamPlus_im hσL hσR hρ0 (by linarith)).ne'
    · exact (lamMinus_im hσL hσR hρ0 (by linarith)).ne
  have hρsq : ρ ^ 2 ≤ 1 := by nlinarith
  have hlam_norm : ‖lam‖ = σL / σR := by
    rcases hlam with rfl | rfl
    · exact norm_lamPlus hσL hσR hρsq
    · exact norm_lamMinus hσL hσR hρsq
  have hy : 0 < σL / σR := by positivity
  set a : ℝ → ℝ := fun t => ‖u t‖ + ‖v t‖ with ha
  have hat : Tendsto a (𝓝[>] 0) (𝓝 0) := by simpa [ha] using hut.norm.add hvt.norm
  have haη : ∀ᶠ t in 𝓝[>] (0 : ℝ), a t ^ η ≤ 1 := by
    filter_upwards [(tendsto_order.1 hat).2 1 one_pos, self_mem_nhdsWithin] with t ht ht0
    exact Real.rpow_le_one (by simp only [ha]; positivity) ht.le hη0.le
  set κ : ℝ := min (|lam.im| / 2) (σL / σR / 2) with hκ
  have hκpos : 0 < κ := lt_min (by have := abs_pos.2 hlam_im; positivity) (by positivity)
  have ev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖u t / v t - lam‖ ≤ a t ^ η ∧ ‖u t / v t - lam‖ ≤ κ := by
    have h1 := (isLittleO_iff.1 hlo) one_pos
    have h2 := (isLittleO_iff.1 hlo) hκpos
    have hapos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ a t := Eventually.of_forall fun t => by
      simp only [ha]; positivity
    filter_upwards [h1, h2, haη, hapos] with t ht1 ht2 ht3 ht4
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht4 _)] at ht1 ht2
    refine ⟨by linarith, ?_⟩
    calc _ ≤ κ * a t ^ η := ht2
      _ ≤ κ * 1 := by gcongr
      _ = κ := mul_one _
  obtain ⟨r₁, hr₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (ev1.and (Ioo_mem_nhdsGT hrpos))
  refine ⟨r₁, hr₁, lam, hlam, max (Real.pi / ‖lam‖) (2 / (σL / σR)), 2 / (σL / σR),
    lt_max_of_lt_left (by have : 0 < ‖lam‖ := by rw [hlam_norm]; exact hy
                          positivity), by positivity, fun t ht => ?_⟩
  obtain ⟨⟨hz1, hz2⟩, htr⟩ := hsub ht
  have hε0 := hGt t htr
  have hδ0 := hHt t htr
  refine ⟨hε0, hδ0, ?_, ?_, ?_⟩
  · have hre : 0 ≤ (lawDefect qG t).re := eps_re_nonneg_real hG0 hG1 t
    have hre' : 0 ≤ (lawDefect qH t).re := eps_re_nonneg_real hH0 hH1 t
    have hζ : ‖starRingEnd ℂ (lawDefect qG t) / lawDefect qH t - lam‖ ≤ |lam.im| / 2 := by
      have := hz2.trans (min_le_left _ _)
      simpa [hu_eq, hv] using this
    have := abs_arg_add_arg_add_le hre hre' hε0 hδ0 hlam_im hζ
    have hζ1 : ‖starRingEnd ℂ (lawDefect qG t) / lawDefect qH t - lam‖ ≤
        a t ^ η := by simpa [hu_eq, hv] using hz1
    calc _ ≤ Real.pi * ‖starRingEnd ℂ (lawDefect qG t) / lawDefect qH t - lam‖ / ‖lam‖ := this
      _ ≤ Real.pi / ‖lam‖ * a t ^ η := by
          rw [mul_div_right_comm]; gcongr
      _ ≤ _ := by
          simp only [ha, hu_eq, hv, Complex.norm_conj]
          gcongr
          exact le_max_left _ _
  · have hζ1 : ‖starRingEnd ℂ (lawDefect qG t) / lawDefect qH t - lam‖ ≤ a t ^ η := by
      simpa [hu_eq, hv] using hz1
    have hζ2 : ‖starRingEnd ℂ (lawDefect qG t) / lawDefect qH t - lam‖ ≤ κ := by
      simpa [hu_eq, hv] using hz2
    set x : ℝ := ‖lawDefect qG t‖ / ‖lawDefect qH t‖ with hx
    have hxn : ‖starRingEnd ℂ (lawDefect qG t) / lawDefect qH t‖ = x := by
      simp [hx, norm_div]
    have hxy : |x - σL / σR| ≤ ‖starRingEnd ℂ (lawDefect qG t) / lawDefect qH t - lam‖ := by
      rw [← hxn, ← hlam_norm]; exact abs_norm_sub_norm_le _ _
    have hxy2 : |x - σL / σR| ≤ σL / σR / 2 := hxy.trans (hζ2.trans (min_le_right _ _))
    have := abs_log_sub_log_le hy hxy2
    calc _ ≤ 2 * |x - σL / σR| / (σL / σR) := this
      _ ≤ 2 * a t ^ η / (σL / σR) := by gcongr; exact hxy.trans hζ1
      _ = 2 / (σL / σR) * a t ^ η := by ring
      _ ≤ _ := by
          simp only [ha, hu_eq, hv, Complex.norm_conj]
          gcongr
          exact le_max_right _ _
  · have hζ2 : ‖starRingEnd ℂ (lawDefect qG t) / lawDefect qH t - lam‖ ≤ κ := by
      simpa [hu_eq, hv] using hz2
    set x : ℝ := ‖lawDefect qG t‖ / ‖lawDefect qH t‖ with hx
    have hxn : ‖starRingEnd ℂ (lawDefect qG t) / lawDefect qH t‖ = x := by
      simp [hx, norm_div]
    have hxy : |x - σL / σR| ≤ ‖starRingEnd ℂ (lawDefect qG t) / lawDefect qH t - lam‖ := by
      rw [← hxn, ← hlam_norm]; exact abs_norm_sub_norm_le _ _
    have hxy2 : |x - σL / σR| ≤ σL / σR / 2 := hxy.trans (hζ2.trans (min_le_right _ _))
    have hx2 : σL / σR / 2 ≤ x := by have := (abs_le.1 hxy2).1; linarith
    have hδn : 0 < ‖lawDefect qH t‖ := norm_pos_iff.2 hδ0
    rw [hx, le_div_iff₀ hδn] at hx2
    rw [div_mul_eq_mul_div, ← div_mul_eq_mul_div] at *
    have : ‖lawDefect qH t‖ * (σL / σR) ≤ 2 * ‖lawDefect qG t‖ := by linarith
    rw [show 2 / (σL / σR) * ‖lawDefect qG t‖ = (2 * ‖lawDefect qG t‖) / (σL / σR) by ring,
      le_div_iff₀ hy]
    exact this

end BipolarUniversality.Sec5
