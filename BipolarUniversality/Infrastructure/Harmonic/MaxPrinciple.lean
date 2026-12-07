module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Order.CompletePartialOrder

/-!
# Maximum principle for harmonic functions from the mean-value property.

Infrastructure for Proposition 5.7 of the source paper (harmonic functions on a half-disc).
-/

public section

open Complex Set Filter Asymptotics InnerProductSpace Topology MeasureTheory Metric
open scoped ComplexConjugate

namespace BipolarUniversality.Harmonic

theorem eq_zero_of_circleAverage_eq_zero {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℝ}
    (hc : ContinuousOn f (sphere c ρ)) (hnn : ∀ p ∈ sphere c ρ, 0 ≤ f p)
    (h0 : Real.circleAverage f c ρ = 0) : ∀ p ∈ sphere c ρ, f p = 0 := by
  intro p hp
  by_contra hne
  have hpos : 0 < f p := lt_of_le_of_ne (hnn p hp) (Ne.symm hne)
  have hsph : sphere c ρ = sphere c |ρ| := by rw [abs_of_pos hρ]
  obtain ⟨θ0, hθ0, rfl⟩ : p ∈ circleMap c ρ '' Ioc 0 (2 * Real.pi) := by
    rw [image_circleMap_Ioc, abs_of_pos hρ]; exact hp
  have hcont : Continuous fun θ => f (circleMap c ρ θ) := by
    exact hc.comp_continuous (continuous_circleMap c ρ) (fun θ => circleMap_mem_sphere c hρ.le θ)
  have hint : 0 < ∫ θ in (0:ℝ)..2 * Real.pi, f (circleMap c ρ θ) := by
    refine intervalIntegral.integral_pos (by positivity) hcont.continuousOn
      (fun θ _ => hnn _ (circleMap_mem_sphere c hρ.le θ)) ⟨θ0, ⟨hθ0.1.le, hθ0.2⟩, hpos⟩
  rw [Real.circleAverage_def] at h0
  have : (∫ θ in (0:ℝ)..2 * Real.pi, f (circleMap c ρ θ)) = 0 := by
    have h2 : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
    simpa [h2] using h0
  linarith

theorem harmonic_le_of_frontier_le {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : ℂ → ℝ} (hu : HarmonicOnNhd u Ω) (hc : ContinuousOn u (closure Ω)) {M : ℝ}
    (hM : ∀ z ∈ frontier Ω, u z ≤ M) : ∀ z ∈ closure Ω, u z ≤ M := by
  by_contra hcon
  simp only [not_forall, not_le] at hcon
  obtain ⟨z0, hz0, hz0M⟩ := hcon
  have hcomp : IsCompact (closure Ω) := hb.isCompact_closure
  obtain ⟨zm, hzm, hmax⟩ := hcomp.exists_isMaxOn ⟨z0, hz0⟩ hc
  set m := u zm with hm
  have hmM : M < m := lt_of_lt_of_le hz0M (hmax hz0)
  set K : Set ℂ := closure Ω ∩ u ⁻¹' {m} with hK
  have hKc : IsCompact K := by
    refine hcomp.of_isClosed_subset ?_ inter_subset_left
    exact hc.preimage_isClosed_of_isClosed isClosed_closure (isClosed_singleton (x := m))
  have hzmK : zm ∈ K := ⟨hzm, rfl⟩
  obtain ⟨z1, hz1K, hz1max⟩ := hKc.exists_isMaxOn ⟨zm, hzmK⟩ Complex.continuous_re.continuousOn
  have hz1cl : z1 ∈ closure Ω := hz1K.1
  have hz1m : u z1 = m := hz1K.2
  by_cases hfr : z1 ∈ frontier Ω
  · exact absurd (hz1m ▸ hM z1 hfr) (not_le.2 hmM)
  have hz1Ω : z1 ∈ Ω := by
    by_contra hn
    exact hfr ⟨hz1cl, by rwa [hΩ.interior_eq]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ z1 hz1Ω
  set ρ : ℝ := ε / 2 with hρ
  have hρpos : 0 < ρ := by positivity
  have hcb : closedBall z1 ρ ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hball
  have hharm : HarmonicOnNhd u (closedBall z1 |ρ|) := by
    rw [abs_of_pos hρpos]; exact hu.mono hcb
  have havg : Real.circleAverage u z1 ρ = m := by rw [hharm.circleAverage_eq, hz1m]
  have hsph : sphere z1 ρ ⊆ Ω := sphere_subset_closedBall.trans hcb
  have hcs : ContinuousOn (fun p => m - u p) (sphere z1 ρ) :=
    continuousOn_const.sub (hc.mono (hsph.trans subset_closure))
  have hint : CircleIntegrable u z1 ρ :=
    (hc.mono (hsph.trans subset_closure)).circleIntegrable hρpos.le
  have hzero : Real.circleAverage (fun p => m - u p) z1 ρ = 0 := by
    have := Real.circleAverage_sub (circleIntegrable_const m z1 ρ) hint
    simp only [Pi.sub_def] at this
    rw [this, Real.circleAverage_const, havg, sub_self]
  have hnn : ∀ p ∈ sphere z1 ρ, 0 ≤ m - u p := fun p hp =>
    sub_nonneg.2 (hmax (subset_closure (hsph hp)))
  have hall := eq_zero_of_circleAverage_eq_zero hρpos hcs hnn hzero
  set p : ℂ := z1 + ρ with hp
  have hpsph : p ∈ sphere z1 ρ := by
    rw [mem_sphere_iff_norm]; simp [hp, abs_of_pos hρpos]
  have hup : u p = m := by linarith [hall p hpsph]
  have hpK : p ∈ K := ⟨subset_closure (hsph hpsph), hup⟩
  have := hz1max hpK
  simp only [hp, Complex.add_re, Complex.ofReal_re, mem_ofPred_eq] at this
  linarith

end BipolarUniversality.Harmonic
