/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.halfDiskPunctured
public import BipolarUniversality.Frozen.Defs.halfDiskOpen
public import BipolarUniversality.Infrastructure.Harmonic.Prop57

/-!
# Provider for `BipolarUniversality.prop_5_7_gradient`

Bridge from `BipolarUniversality.Harmonic.prop57_gradient` (stated with the infrastructure half-discs) to the frozen half-discs,
which have the same bodies (the `exact` unfolds them).
-/

public section

namespace BipolarUniversality.Internal

open Complex Set Filter Asymptotics InnerProductSpace Topology MeasureTheory Metric

theorem prop_5_7_gradient (r₀ : ℝ) (hr₀ : 0 < r₀) (S : ℂ → ℝ)
    (h1h : HarmonicOnNhd S (halfDiskOpen r₀))
    (h1c : ContinuousOn S (halfDiskPunctured r₀))
    (h2c : ContinuousOn (fun t : ℝ => S t) (Ioo (-r₀) r₀))
    (h2b : ∃ M : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ M)
    (h3 : S =o[𝓝[halfDiskPunctured r₀] 0] fun z : ℂ => ‖z‖⁻¹)
    (ξ : ℝ) (hξ : ξ ∈ Ioo (0 : ℝ) 1)
    (h4 : ∃ C : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ C * |t| ^ ξ) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ y : ℝ, 0 < y → y < r₁ → ‖gradient S (I * y)‖ ≤ C * y ^ (ξ - 1) := by
  exact BipolarUniversality.Harmonic.prop57_gradient r₀ hr₀ S h1h h1c h2c h2b h3 ξ hξ h4

end BipolarUniversality.Internal
