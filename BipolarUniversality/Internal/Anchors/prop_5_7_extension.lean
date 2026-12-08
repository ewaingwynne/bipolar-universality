/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.halfDiskPunctured
public import BipolarUniversality.Frozen.Defs.halfDiskOpen
public import BipolarUniversality.Infrastructure.Harmonic.Prop57

/-!
# Provider for `BipolarUniversality.prop_5_7_extension`

Bridge from `BipolarUniversality.Harmonic.prop57_extension` (stated with the infrastructure half-discs) to the frozen half-discs,
which have the same bodies (the `exact` unfolds them).
-/

public section

namespace BipolarUniversality.Internal

open Complex Set Filter Asymptotics InnerProductSpace Topology MeasureTheory Metric

theorem prop_5_7_extension (r₀ : ℝ) (hr₀ : 0 < r₀) (S : ℂ → ℝ)
    (h1h : HarmonicOnNhd S (halfDiskOpen r₀))
    (h1c : ContinuousOn S (halfDiskPunctured r₀))
    (h2c : ContinuousOn (fun t : ℝ => S t) (Ioo (-r₀) r₀))
    (h2b : ∃ M : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ M)
    (h3 : S =o[𝓝[halfDiskPunctured r₀] 0] fun z : ℂ => ‖z‖⁻¹) :
    ContinuousOn S (insert 0 (halfDiskPunctured r₀)) := by
  exact BipolarUniversality.Harmonic.prop57_extension r₀ hr₀ S h1h h1c h2c h2b h3

end BipolarUniversality.Internal
