module

public import BipolarUniversality.Infrastructure.Harmonic.FTC

/-!
# Limit along the imaginary axis from an integrable gradient bound

If `U : ℂ → ℝ` is differentiable along the open segment `{i s | 0 < s < r₀}` with
`‖∇U (i s)‖ ≤ C s ^ (ξ - 1)`, `ξ > 0`, then `y ↦ U (i y)` has a (finite) limit as `y ↓ 0`.  This is the
Cauchy-criterion step of Lemma 5.8 of the source paper (`paper.txt:L3283-L3310`, PDF p. 52).
-/

public section

open Complex Set Filter Topology
open BipolarUniversality.Harmonic

namespace BipolarUniversality.Sec5Aux

/-- Two-point version of the FTC step: for `0 < a ≤ y < r₀`,
`|U (i y) - U (i a)| ≤ C (y ^ ξ - a ^ ξ) / ξ`. -/
theorem abs_sub_le_of_norm_fderiv_le_rpow {U : ℂ → ℝ} {r₀ C ξ : ℝ} (hξ : 0 < ξ)
    (hd : ∀ s ∈ Ioo 0 r₀, DifferentiableAt ℝ U (I * s))
    (hg : ∀ s ∈ Ioo 0 r₀, ‖fderiv ℝ U (I * s)‖ ≤ C * s ^ (ξ - 1))
    {a y : ℝ} (ha : 0 < a) (hay : a ≤ y) (hy : y < r₀) :
    |U (I * y) - U (I * a)| ≤ C * (y ^ ξ - a ^ ξ) / ξ := by
  have hsub : Icc a y ⊆ Ioo 0 r₀ := fun s hs => ⟨ha.trans_le hs.1, lt_of_le_of_lt hs.2 hy⟩
  let f : ℝ → ℝ := fun s => U (I * (s : ℂ)) - U (I * (a : ℂ))
  let B : ℝ → ℝ := fun s => C * (s ^ ξ - a ^ ξ) / ξ
  have hf' : ∀ s ∈ Icc a y, HasDerivAt f (fderiv ℝ U (I * s) I) s := fun s hs =>
    (hasDerivAt_comp_imaginary_axis (hd s (hsub hs))).sub_const _
  have hB' : ∀ s ∈ Icc a y, HasDerivAt B (C * s ^ (ξ - 1)) s := by
    intro s hs
    have hs0 : 0 < s := (hsub hs).1
    have h0' := Real.hasDerivAt_rpow_const (p := ξ) (Or.inl hs0.ne')
    have h := ((h0'.sub_const (a ^ ξ)).const_mul C).div_const ξ
    convert h using 1
    field_simp
  have hmain := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := f) (a := a) (b := y)
    (f' := fun s => fderiv ℝ U (I * s) I) (B := B) (B' := fun s => C * s ^ (ξ - 1))
    (fun s hs => (hf' s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hf' s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [f, B]) (fun s hs => (hB' s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hB' s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => by
      have hs' : s ∈ Ioo 0 r₀ := hsub (Ico_subset_Icc_self hs)
      exact (Real.norm_eq_abs _ ▸ abs_fderiv_imaginary_axis_le U _).trans (hg s hs'))
    (x := y) ⟨hay, le_rfl⟩
  simpa [f, B] using hmain

/-- The limit of `U (i y)` as `y ↓ 0` exists. -/
theorem exists_tendsto_of_norm_fderiv_le_rpow {U : ℂ → ℝ} {r₀ C ξ : ℝ} (hr₀ : 0 < r₀) (hξ : 0 < ξ)
    (hd : ∀ s ∈ Ioo 0 r₀, DifferentiableAt ℝ U (I * s))
    (hg : ∀ s ∈ Ioo 0 r₀, ‖fderiv ℝ U (I * s)‖ ≤ C * s ^ (ξ - 1)) :
    ∃ L : ℝ, Tendsto (fun s : ℝ => U (I * (s : ℂ))) (𝓝[>] 0) (𝓝 L) := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hg (r₀ / 2) ⟨by positivity, by linarith⟩)
    have hp : 0 < (r₀ / 2) ^ (ξ - 1) := Real.rpow_pos_of_pos (by positivity) _
    exact nonneg_of_mul_nonneg_left this hp
  set f : ℝ → ℝ := fun s => U (I * (s : ℂ)) with hf
  have hcauchy : Cauchy (Filter.map f (𝓝[>] (0 : ℝ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    set η₀ : ℝ := ε * ξ / (2 * (C + 1)) with hη₀
    have hη₀pos : 0 < η₀ := by positivity
    set δ : ℝ := min (r₀ / 2) (η₀ ^ (1 / ξ)) with hδ
    have hδpos : 0 < δ := lt_min (by positivity) (Real.rpow_pos_of_pos hη₀pos _)
    have hδr : δ < r₀ := (min_le_left _ _).trans_lt (by linarith)
    have hδξ : δ ^ ξ ≤ η₀ := by
      calc δ ^ ξ ≤ (η₀ ^ (1 / ξ)) ^ ξ :=
            Real.rpow_le_rpow hδpos.le (min_le_right _ _) hξ.le
        _ = η₀ := by rw [← Real.rpow_mul hη₀pos.le, one_div, inv_mul_cancel₀ hξ.ne', Real.rpow_one]
    refine ⟨f '' Ioo 0 δ, image_mem_map (Ioo_mem_nhdsGT hδpos), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have key : ∀ a b : ℝ, a ∈ Ioo 0 δ → b ∈ Ioo 0 δ → a ≤ b → |f b - f a| ≤ C * δ ^ ξ / ξ := by
      intro a b ha hb hab
      have h1 := abs_sub_le_of_norm_fderiv_le_rpow hξ hd hg ha.1 hab (hb.2.trans hδr)
      refine h1.trans ?_
      have : 0 ≤ a ^ ξ := Real.rpow_nonneg ha.1.le _
      have : b ^ ξ ≤ δ ^ ξ := Real.rpow_le_rpow hb.1.le hb.2.le hξ.le
      gcongr
      linarith
    have hbound : ∀ a b : ℝ, a ∈ Ioo 0 δ → b ∈ Ioo 0 δ → |f a - f b| ≤ C * δ ^ ξ / ξ := by
      intro a b ha hb
      rcases le_total a b with h | h
      · rw [abs_sub_comm]; exact key a b ha hb h
      · exact key b a hb ha h
    rw [Real.dist_eq]
    refine (hbound a b ha hb).trans_lt ?_
    calc C * δ ^ ξ / ξ ≤ C * η₀ / ξ := by gcongr
      _ = C * ε / (2 * (C + 1)) := by rw [hη₀]; field_simp
      _ < ε := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
  exact ⟨L, hL⟩

end BipolarUniversality.Sec5Aux
