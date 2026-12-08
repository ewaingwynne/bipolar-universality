module

public import BipolarUniversality.Internal.Sec6.Ratio
public import BipolarUniversality.Infrastructure.Sec6Aux.Winding
public import BipolarUniversality.Internal.Sec5.Expansion

/-!
# Lemmas 6.5, 6.6, 6.7 and Remark 6.4: the boundary behaviour of `T₁`, `T₂`

Source: `paper.txt:L3790-L3960`, PDF pp. 59-64.

`T1s qG qH κ k z = Lex qG z + Lex qH z - κ Log (-iz) - i k` and `T2s qG qH c z = Lex qG z - Lex qH z - c`
are the functions (6.20), (6.21) with `κ = 2((m-n)π - θ)/π`, `k = (m+n)π`.
`sdp_boundary`: for suitable integers `n, m` and `θ = arccos ρ`, on the real axis
`|Im T₁(t)| ≤ C |t|^η` and `|Re T₂(t)| ≤ C |t|^η`.  Along the way `λ = λ₊` (Remark 6.4, from Lemma A.6).
-/

@[expose] public section

open Complex Filter Topology Asymptotics Set
open BipolarUniversality.CharFun BipolarUniversality.Sec5 BipolarUniversality.Sec6Aux
  BipolarUniversality.Harmonic

namespace BipolarUniversality.Sec6

/-- `T₁(z)` of (6.20). -/
noncomputable def T1s (qG qH : ℤ → ℝ) (κ k : ℝ) (z : ℂ) : ℂ :=
  Lex qG z + Lex qH z - (κ : ℂ) * Complex.log (-I * z) - (k : ℂ) * I

/-- `T₂(z)` of (6.21), `c = log (σ_L/σ_R)`. -/
noncomputable def T2s (qG qH : ℤ → ℝ) (c : ℝ) (z : ℂ) : ℂ :=
  Lex qG z - Lex qH z - (c : ℂ)

variable {σL σR ρ η : ℝ} {qG qH : ℤ → ℝ}

theorem T1s_im_pos (κ k : ℝ) {t : ℝ} (ht : 0 < t) :
    (T1s qG qH κ k t).im = (Lex qG t).im + (Lex qH t).im + κ * (Real.pi / 2) - k := by
  simp only [T1s, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.log_im]
  rw [arg_neg_I_mul_real_pos ht]
  ring

theorem T1s_im_neg (κ k : ℝ) {t : ℝ} (ht : t < 0) :
    (T1s qG qH κ k t).im = (Lex qG t).im + (Lex qH t).im - κ * (Real.pi / 2) - k := by
  simp only [T1s, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.log_im]
  rw [arg_neg_I_mul_real_neg ht]
  ring

theorem T2s_re (c : ℝ) (z : ℂ) : (T2s qG qH c z).re = (Lex qG z).re - (Lex qH z).re - c := by
  simp [T2s]

/-- The first absolute moment of a pair of laws. -/
noncomputable def momB (qG qH : ℤ → ℝ) : ℝ := (∑' k : ℤ, |(k : ℝ)| * qG k) + ∑' k : ℤ, |(k : ℝ)| * qH k

theorem momB_nonneg (hG : SdpLaw qG) (hH : SdpLaw qH) : 0 ≤ momB qG qH := by
  unfold momB
  have h1 : 0 ≤ ∑' k : ℤ, |(k : ℝ)| * qG k :=
    tsum_nonneg fun k => mul_nonneg (abs_nonneg _) (hG.nonneg k)
  have h2 : 0 ≤ ∑' k : ℤ, |(k : ℝ)| * qH k :=
    tsum_nonneg fun k => mul_nonneg (abs_nonneg _) (hH.nonneg k)
  linarith

theorem apow_le (hG : SdpLaw qG) (hH : SdpLaw qH) (hη : 0 ≤ η) (t : ℝ) :
    (‖lawDefect qG t‖ + ‖lawDefect qH t‖) ^ η ≤ momB qG qH ^ η * |t| ^ η := by
  have h1 := Sec6Aux.norm_lawDefect_real_le hG.nonneg hG.sum_one hG.mean t
  have h2 := Sec6Aux.norm_lawDefect_real_le hH.nonneg hH.sum_one hH.mean t
  have hsum : ‖lawDefect qG t‖ + ‖lawDefect qH t‖ ≤ momB qG qH * |t| := by
    unfold momB; linarith
  calc (‖lawDefect qG t‖ + ‖lawDefect qH t‖) ^ η ≤ (momB qG qH * |t|) ^ η :=
        Real.rpow_le_rpow (by positivity) hsum hη
    _ = momB qG qH ^ η * |t| ^ η := Real.mul_rpow (momB_nonneg hG hH) (abs_nonneg _)

/-- Remark 6.4: `λ = λ₊`, i.e. `arg λ ≥ 0` (from Lemma A.6). -/
theorem arg_lam_nonneg {r₂ C₂ θ : ℝ} (hr₂ : 0 < r₂) (hG : SdpLaw qG) (hH : SdpLaw qH) (hη : 0 < η)
    (hb : ∀ t ∈ Set.Ioo 0 r₂, |(lawDefect qG t).arg + (lawDefect qH t).arg - θ| ≤ C₂ * t ^ η) :
    0 ≤ θ := by
  by_contra hneg
  push Not at hneg
  have hlim : Tendsto (fun t : ℝ => C₂ * t ^ η) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ η) (𝓝 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 η (Or.inr hη.le)).tendsto
      rwa [Real.zero_rpow hη.ne'] at this
    have := (h1.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).const_mul C₂
    simpa using this
  have hev := (tendsto_order.1 hlim).2 (-θ) (by linarith)
  have e2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 r₂ := Ioo_mem_nhdsGT hr₂
  have e3 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 (min r₂ Real.pi) :=
    Ioo_mem_nhdsGT (lt_min hr₂ Real.pi_pos)
  obtain ⟨t, ht1, ht2, ht3⟩ := (hev.and (e2.and e3)).exists
  have htπ : t < Real.pi := ht3.2.trans_le (min_le_right _ _)
  obtain ⟨hre1, him1⟩ := lawDefect_re_im_nonneg qG hG.nonneg hG.sum_one hG.supp hG.mean t ht2.1 htπ
  obtain ⟨hre2, him2⟩ := lawDefect_re_im_nonneg qH hH.nonneg hH.sum_one hH.supp hH.mean t ht2.1 htπ
  have a1 : 0 ≤ (lawDefect qG t).arg := Complex.arg_nonneg_iff.2 him1
  have a2 : 0 ≤ (lawDefect qH t).arg := Complex.arg_nonneg_iff.2 him2
  have := hb t ht2
  have := (abs_le.1 this).2
  linarith

/-- Boundary data of §6.2 (Lemmas 6.5, 6.6, 6.7, Remark 6.4). -/
theorem sdp_boundary (hσL : 0 < σL) (hσR : 0 < σR) (hρ0 : -1 < ρ) (hρ1 : ρ < 0) (hη0 : 0 < η)
    (hG : SdpLaw qG) (hH : SdpLaw qH) (h61 : Rel61 σL σR ρ η qG qH) :
    ∃ (r₀ cG cH : ℝ) (n m : ℤ) (C : ℝ), 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧ 0 < cG ∧ 0 < cH ∧
      (∀ z ∈ halfDiskPunctured r₀, cG ≤ (defectM qG z).re) ∧
      (∀ z ∈ halfDiskPunctured r₀, cH ≤ (defectM qH z).re) ∧ 0 < C ∧
      ∀ t : ℝ, 0 < |t| → |t| < r₀ →
        |(T1s qG qH (2 * (((m - n : ℤ) : ℝ) * Real.pi - Real.arccos ρ) / Real.pi)
            (((m + n : ℤ) : ℝ) * Real.pi) t).im| ≤ C * |t| ^ η ∧
        |(T2s qG qH (Real.log (σL / σR)) t).re| ≤ C * |t| ^ η := by
  obtain ⟨r₁, hr₁, lam, hlam, C₁, hC₁, hb⟩ := sdp_ratio hσL hσR hρ0 hρ1 hη0 hG hH h61
  obtain ⟨rG, cG, hrG, hrG', hcG, hMG⟩ := exists_defectM_lb hG
  obtain ⟨rH, cH, hrH, hrH', hcH, hMH⟩ := exists_defectM_lb hH
  set r₀ : ℝ := min (min rG rH) r₁ with hr₀
  have hr₀pos : 0 < r₀ := lt_min (lt_min hrG hrH) hr₁
  have hr₀G : r₀ ≤ rG := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀H : r₀ ≤ rH := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀₁ : r₀ ≤ r₁ := min_le_right _ _
  have hr₀h : r₀ ≤ 1 / 2 := hr₀G.trans hrG'
  have hsubG : halfDiskPunctured r₀ ⊆ halfDiskPunctured rG := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans_le hr₀G⟩
  have hsubH : halfDiskPunctured r₀ ⊆ halfDiskPunctured rH := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans_le hr₀H⟩
  have hMG' : ∀ z ∈ halfDiskPunctured r₀, cG ≤ (defectM qG z).re := fun z hz => hMG z (hsubG hz)
  have hMH' : ∀ z ∈ halfDiskPunctured r₀, cH ≤ (defectM qH z).re := fun z hz => hMH z (hsubH hz)
  have hMGp : ∀ z ∈ halfDiskPunctured r₀, 0 < (defectM qG z).re := fun z hz => hcG.trans_le (hMG' z hz)
  have hMHp : ∀ z ∈ halfDiskPunctured r₀, 0 < (defectM qH z).re := fun z hz => hcH.trans_le (hMH' z hz)
  set θ : ℝ := lam.arg with hθ
  set B : ℝ := momB qG qH with hB
  set C₂ : ℝ := C₁ * B ^ η with hC₂
  have hC₂0 : 0 ≤ C₂ := mul_nonneg hC₁.le (Real.rpow_nonneg (momB_nonneg hG hH) _)
  have hbd : ∀ t ∈ Set.Ioo 0 r₀, |(lawDefect qG t).arg + (lawDefect qH t).arg - θ| ≤ C₂ * |t| ^ η ∧
      |Real.log (‖lawDefect qG t‖ / ‖lawDefect qH t‖) - Real.log (σL / σR)| ≤ C₂ * |t| ^ η ∧
      lawDefect qG t ≠ 0 ∧ lawDefect qH t ≠ 0 := by
    intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := hb t ⟨ht.1, ht.2.trans_le hr₀₁⟩
    have := apow_le hG hH hη0.le t
    refine ⟨h3.trans ?_, h4.trans ?_, h1, h2⟩ <;> exact (mul_le_mul_of_nonneg_left this hC₁.le).trans (by rw [hC₂, mul_assoc])
  -- Remark 6.4
  have hθ0 : 0 ≤ θ := by
    refine arg_lam_nonneg (r₂ := r₀) (C₂ := C₂) (η := η) hr₀pos hG hH hη0 fun t ht => ?_
    have := (hbd t ht).1
    rwa [abs_of_pos ht.1] at this
  have hlamP : lam = lamPlus σL σR ρ := by
    rcases hlam with h | h
    · exact h
    · exfalso
      have : lam.arg < 0 := Complex.arg_neg_iff.2 (h ▸ lamMinus_im hσL hσR hρ0 (by linarith))
      linarith
  have hθρ : θ = Real.arccos ρ := by
    rw [hθ, hlamP]; exact arg_lamPlus hσL hσR hρ0 hρ1
  -- windings
  obtain ⟨nG, hnG⟩ := exists_winding hG (r := r₀) hr₀h hMGp (a := 0) (b := r₀)
    (fun t ht => ⟨by rw [abs_of_pos ht.1]; exact ht.1, by rw [abs_of_pos ht.1]; exact ht.2⟩)
  obtain ⟨nH, hnH⟩ := exists_winding hH (r := r₀) hr₀h hMHp (a := 0) (b := r₀)
    (fun t ht => ⟨by rw [abs_of_pos ht.1]; exact ht.1, by rw [abs_of_pos ht.1]; exact ht.2⟩)
  obtain ⟨mG, hmG⟩ := exists_winding hG (r := r₀) hr₀h hMGp (a := -r₀) (b := 0)
    (fun t ht => ⟨by rw [abs_of_neg ht.2]; linarith [ht.2], by rw [abs_of_neg ht.2]; linarith [ht.1]⟩)
  obtain ⟨mH, hmH⟩ := exists_winding hH (r := r₀) hr₀h hMHp (a := -r₀) (b := 0)
    (fun t ht => ⟨by rw [abs_of_neg ht.2]; linarith [ht.2], by rw [abs_of_neg ht.2]; linarith [ht.1]⟩)
  refine ⟨r₀, cG, cH, nG + nH, mG + mH, C₂ + 1, hr₀pos, hr₀h, hcG, hcH, hMG', hMH', by linarith, ?_⟩
  have hκ : ∀ κ : ℝ, κ = 2 * ((((mG + mH) - (nG + nH) : ℤ) : ℝ) * Real.pi - Real.arccos ρ) / Real.pi →
      κ * (Real.pi / 2) = (((mG + mH) - (nG + nH) : ℤ) : ℝ) * Real.pi - θ := by
    intro κ hκ
    rw [hκ, hθρ]; field_simp
  intro t h0 h1
  have hconj : ∀ q : ℤ → ℝ, lawDefect q (t : ℂ) = starRingEnd ℂ (lawDefect q ((-t : ℝ) : ℂ)) := fun q => by
    have := eps_neg_real (q := q) (-t); rwa [neg_neg] at this
  have hnorm : ∀ q : ℤ → ℝ, ‖lawDefect q (t : ℂ)‖ = ‖lawDefect q ((-t : ℝ) : ℂ)‖ := fun q => by
    rw [hconj q, Complex.norm_conj]
  have hmemt : (t : ℂ) ∈ halfDiskPunctured r₀ := real_mem_halfDiskPunctured h0 h1
  have hT2 : (T2s qG qH (Real.log (σL / σR)) t).re =
      Real.log (‖lawDefect qG t‖ / ‖lawDefect qH t‖) - Real.log (σL / σR) := by
    rw [T2s_re, re_Lex hr₀h hMGp hmemt, re_Lex hr₀h hMHp hmemt]
    have n1 := norm_pos_iff.2 (lawDefect_ne_zero hr₀h hMGp hmemt)
    have n2 := norm_pos_iff.2 (lawDefect_ne_zero hr₀h hMHp hmemt)
    rw [Real.log_div n1.ne' n2.ne']
  rcases lt_or_gt_of_ne (abs_pos.1 h0) with hneg | hpos
  · -- `t < 0`
    have hs : -t ∈ Set.Ioo 0 r₀ := ⟨by linarith, by rw [abs_of_neg hneg] at h1; linarith⟩
    obtain ⟨hb1, hb2, -, -⟩ := hbd (-t) hs
    rw [abs_of_neg hneg]
    have hpow : |(-t)| ^ η = (-t) ^ η := by rw [abs_of_pos hs.1]
    rw [hpow] at hb1 hb2
    have hre1 := lawDefect_re_nonneg qG hG.nonneg hG.sum_one (-t)
    have hre2 := lawDefect_re_nonneg qH hH.nonneg hH.sum_one (-t)
    have hneg1 := hmG t ⟨by rw [abs_of_neg hneg] at h1; linarith, hneg⟩
    have hneg2 := hmH t ⟨by rw [abs_of_neg hneg] at h1; linarith, hneg⟩
    have hk := hκ _ rfl
    have hpow1 : C₂ * (-t) ^ η ≤ (C₂ + 1) * (-t) ^ η := by
      have : 0 ≤ (-t) ^ η := Real.rpow_nonneg hs.1.le _
      nlinarith
    refine ⟨?_, ?_⟩
    · have himT : (T1s qG qH (2 * ((((mG + mH) - (nG + nH) : ℤ) : ℝ) * Real.pi - Real.arccos ρ) / Real.pi)
          ((((mG + mH) + (nG + nH) : ℤ) : ℝ) * Real.pi) t).im =
          -((lawDefect qG ((-t : ℝ) : ℂ)).arg + (lawDefect qH ((-t : ℝ) : ℂ)).arg - θ) := by
        rw [T1s_im_neg _ _ hneg, hneg1, hneg2, hconj qG, hconj qH, arg_conj_eq_neg (Or.inr hre1),
          arg_conj_eq_neg (Or.inr hre2), hk]
        push_cast; ring
      rw [himT, abs_neg]
      exact hb1.trans hpow1
    · rw [hT2, hnorm qG, hnorm qH]
      exact hb2.trans hpow1
  · have hs : t ∈ Set.Ioo 0 r₀ := ⟨hpos, by rw [abs_of_pos hpos] at h1; exact h1⟩
    obtain ⟨hb1, hb2, -, -⟩ := hbd t hs
    rw [abs_of_pos hpos]
    rw [abs_of_pos hpos] at hb1 hb2
    have hk := hκ _ rfl
    have hpow1 : C₂ * t ^ η ≤ (C₂ + 1) * t ^ η := by
      have : 0 ≤ t ^ η := Real.rpow_nonneg hpos.le _
      nlinarith
    have hpos1 := hnG t hs
    have hpos2 := hnH t hs
    refine ⟨?_, ?_⟩
    · have himT : (T1s qG qH (2 * ((((mG + mH) - (nG + nH) : ℤ) : ℝ) * Real.pi - Real.arccos ρ) / Real.pi)
          ((((mG + mH) + (nG + nH) : ℤ) : ℝ) * Real.pi) t).im =
          (lawDefect qG t).arg + (lawDefect qH t).arg - θ := by
        rw [T1s_im_pos _ _ hpos, hpos1, hpos2, hk]
        push_cast; ring
      rw [himT]
      exact hb1.trans hpow1
    · rw [hT2]
      exact hb2.trans hpow1

end BipolarUniversality.Sec6
