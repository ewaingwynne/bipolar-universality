/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import BipolarUniversality.Frozen.Defs.halfDiskPunctured
public import BipolarUniversality.Frozen.Defs.halfDiskOpen
public import Mathlib
import BipolarUniversality.Internal.Anchors.prop_5_7_extension

/-!
# Proposition 5.7 (a): continuous extension of a harmonic function on a half-disc to the origin

`paper.txt:L3004-L3028`, PDF p. 48 (Proposition 5.7, first conclusion; AUTO-2).  Hypotheses (i)-(iii) are the paper's:
(i) `S` harmonic on `D°` and continuous on `D⁺` (no continuity at `0` is assumed, footnote 20), (ii) `t ↦ S(t)` continuous
and bounded on `(-r₀, r₀)`, (iii) `S(z) = o(|z|⁻¹)` as `z ∈ D⁺ → 0`.  Conclusion: `S` extends continuously to
`D⁺ ∪ {0}`, here on the whole of the original `r₀` (this implies the paper's "after possibly shrinking `r₀`").
-/

@[expose] public section

namespace BipolarUniversality

open Complex Set Filter Asymptotics InnerProductSpace Topology MeasureTheory Metric

/-- Proposition 5.7 (a). -/
theorem prop_5_7_extension (r₀ : ℝ) (hr₀ : 0 < r₀) (S : ℂ → ℝ)
    (h1h : HarmonicOnNhd S (halfDiskOpen r₀))
    (h1c : ContinuousOn S (halfDiskPunctured r₀))
    (h2c : ContinuousOn (fun t : ℝ => S t) (Ioo (-r₀) r₀))
    (h2b : ∃ M : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ M)
    (h3 : S =o[𝓝[halfDiskPunctured r₀] 0] fun z : ℂ => ‖z‖⁻¹) :
    ContinuousOn S (insert 0 (halfDiskPunctured r₀)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.prop_5_7_extension r₀ hr₀ S h1h h1c h2c h2b h3
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
