module

public import BipolarUniversality.Infrastructure.Sec6Aux.ExplicitLog

/-!
# Winding of the explicit logarithm along the real axis (Lemma 6.5, Steps 1-2)

For real `t` in an interval of `(-r, 0) ∪ (0, r)`, `Im Lex q t - arg ε(t)` is a continuous function with
values in `2πℤ`, hence a constant `2πn` on each of the two intervals.  (The paper obtains the same integers
`n`, `m` from a connectedness argument in the half-plane.)
-/

@[expose] public section

open Complex Filter Topology Set
open BipolarUniversality.CharFun BipolarUniversality.Harmonic

namespace BipolarUniversality.Sec6Aux

/-- A continuous function on an interval with values in `2πℤ` is constant. -/
theorem int_const_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Ioo a b))
    (h : ∀ t ∈ Ioo a b, ∃ n : ℤ, f t = 2 * Real.pi * n) :
    ∃ n : ℤ, ∀ t ∈ Ioo a b, f t = 2 * Real.pi * n := by
  by_cases hne : (Ioo a b).Nonempty
  swap
  · refine ⟨0, fun t ht => absurd ⟨t, ht⟩ hne⟩
  obtain ⟨t0, ht0⟩ := hne
  obtain ⟨n0, hn0⟩ := h t0 ht0
  refine ⟨n0, fun t ht => ?_⟩
  obtain ⟨n1, hn1⟩ := h t ht
  by_contra hne'
  have hn : n1 ≠ n0 := fun h' => hne' (by rw [hn1, h'])
  have hsub : uIcc t0 t ⊆ Ioo a b := (convex_Ioo a b).ordConnected.uIcc_subset ht0 ht
  have hcc : ContinuousOn f (uIcc t0 t) := hc.mono hsub
  have hpi := Real.pi_pos
  set v : ℝ := 2 * Real.pi * n0 + (if n0 < n1 then Real.pi else -Real.pi) with hv
  have hvmem : v ∈ uIcc (f t0) (f t) := by
    rw [hn0, hn1, Set.mem_uIcc]
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · right
      have h1 : (n1 : ℝ) + 1 ≤ n0 := by exact_mod_cast hlt
      have : ¬ n0 < n1 := by omega
      simp only [hv, this, ite_false]
      constructor <;> nlinarith
    · left
      have h1 : (n0 : ℝ) + 1 ≤ n1 := by exact_mod_cast hgt
      have : n0 < n1 := hgt
      simp only [hv, this, ite_true]
      constructor <;> nlinarith
  obtain ⟨s, hs, hfs⟩ := intermediate_value_uIcc hcc hvmem
  obtain ⟨m, hm⟩ := h s (hsub hs)
  rw [hm] at hfs
  by_cases hlt : n0 < n1
  · simp only [hv, hlt, ite_true] at hfs
    have : Real.pi * (2 * ((m : ℝ) - n0) - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact hpi.ne' h0
    · have : (2 * (m - n0) : ℤ) = 1 := by exact_mod_cast (by linarith : 2 * ((m : ℝ) - n0) = 1)
      omega
  · simp only [hv, hlt, ite_false] at hfs
    have : Real.pi * (2 * ((m : ℝ) - n0) + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact hpi.ne' h0
    · have : (2 * (m - n0) : ℤ) = -1 := by exact_mod_cast (by linarith : 2 * ((m : ℝ) - n0) = -1)
      omega

variable {q : ℤ → ℝ}

/-- `Im Lex q t ≡ arg ε(t) (mod 2π)` for real `t` in the domain. -/
theorem exists_int_im_Lex {r : ℝ} (hr : r ≤ 1 / 2) (hM : ∀ z ∈ halfDiskPunctured r, 0 < (defectM q z).re)
    {t : ℝ} (ht : (t : ℂ) ∈ halfDiskPunctured r) :
    ∃ n : ℤ, (Lex q t).im - (lawDefect q t).arg = 2 * Real.pi * n := by
  have hex := exp_Lex hr hM ht
  have hne := lawDefect_ne_zero hr hM ht
  have hre := re_Lex hr hM ht
  have hnorm : 0 < ‖lawDefect q t‖ := norm_pos_iff.2 hne
  have h1 : cexp ((Lex q t).im * I) = cexp ((lawDefect q t).arg * I) := by
    have e1 : cexp (Lex q t) = cexp ((Lex q t).re : ℂ) * cexp ((Lex q t).im * I) := by
      rw [← Complex.exp_add]; congr 1; apply Complex.ext <;> simp
    have e2 : cexp ((Lex q t).re : ℂ) = ((‖lawDefect q t‖ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, hre, Real.exp_log hnorm]
    have e3 := Complex.norm_mul_exp_arg_mul_I (lawDefect q t)
    have hn0 : ((‖lawDefect q t‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnorm.ne'
    refine mul_left_cancel₀ hn0 ?_
    calc ((‖lawDefect q t‖ : ℝ) : ℂ) * cexp ((Lex q t).im * I)
        = cexp ((Lex q t).re : ℂ) * cexp ((Lex q t).im * I) := by rw [e2]
      _ = cexp (Lex q t) := e1.symm
      _ = lawDefect q t := hex
      _ = _ := e3.symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

theorem real_mem_halfDiskPunctured {r t : ℝ} (h0 : 0 < |t|) (h1 : |t| < r) :
    (t : ℂ) ∈ halfDiskPunctured r := ⟨by simp, by simpa using h0, by simpa using h1⟩

/-- Lemma 6.5, Steps 1-2: the winding integer is constant along an interval of the real axis. -/
theorem exists_winding (h : SdpLaw q) {r : ℝ} (hr : r ≤ 1 / 2)
    (hM : ∀ z ∈ halfDiskPunctured r, 0 < (defectM q z).re) {a b : ℝ}
    (hab : ∀ t ∈ Ioo a b, 0 < |t| ∧ |t| < r) :
    ∃ n : ℤ, ∀ t ∈ Ioo a b, (Lex q t).im = (lawDefect q t).arg + 2 * Real.pi * n := by
  have hmem : ∀ t ∈ Ioo a b, (t : ℂ) ∈ halfDiskPunctured r := fun t ht =>
    real_mem_halfDiskPunctured (hab t ht).1 (hab t ht).2
  have hL : ContinuousOn (fun t : ℝ => (Lex q (t : ℂ)).im) (Ioo a b) :=
    Complex.continuous_im.comp_continuousOn
      ((continuousOn_Lex h hr hM).comp Complex.continuous_ofReal.continuousOn hmem)
  have hεc : Continuous fun t : ℝ => lawDefect q (t : ℂ) := by
    unfold lawDefect
    exact continuous_const.sub (CharFun.continuous_lawChar_real q h.nonneg h.sum_one)
  have hA : ContinuousOn (fun t : ℝ => (lawDefect q (t : ℂ)).arg) (Ioo a b) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    refine (Complex.continuousAt_arg ?_).comp hεc.continuousAt
    have hne := lawDefect_ne_zero hr hM (hmem t ht)
    rw [Complex.mem_slitPlane_iff]
    have hre := lawDefect_re_nonneg q h.nonneg h.sum_one t
    rcases hre.lt_or_eq with hp | hz
    · exact Or.inl hp
    · right
      intro him
      apply hne
      exact Complex.ext (by simp [← hz]) (by simpa using him)
  obtain ⟨n, hn⟩ := int_const_of_continuousOn (f := fun t : ℝ => (Lex q (t : ℂ)).im - (lawDefect q (t : ℂ)).arg)
    (hL.sub hA) (fun t ht => exists_int_im_Lex hr hM (hmem t ht))
  exact ⟨n, fun t ht => by have := hn t ht; linarith⟩

end BipolarUniversality.Sec6Aux
