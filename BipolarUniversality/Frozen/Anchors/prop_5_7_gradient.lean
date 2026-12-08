/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import BipolarUniversality.Frozen.Defs.halfDiskPunctured
public import BipolarUniversality.Frozen.Defs.halfDiskOpen
public import Mathlib
import BipolarUniversality.Internal.Anchors.prop_5_7_gradient

/-!
# Proposition 5.7 (b): gradient bound for a harmonic function on a half-disc

`paper.txt:L3004-L3028`, PDF p. 48 (Proposition 5.7, second conclusion, (5.26); AUTO-2).  Under (i)-(iii) of
Proposition 5.7 and (iv) `|S(t)| ≤ C |t|^ξ` on `(-r₀, r₀)` for some `ξ ∈ (0, 1)`, after possibly shrinking `r₀` there
is `C > 0` with `|∇S(iy)| ≤ C y^{ξ-1}` for `0 < y < r₀`.  The gradient `∇S` is the Euclidean gradient of the real function
`S` on `ℂ = ℝ²`.
-/

@[expose] public section

namespace BipolarUniversality

open Complex Set Filter Asymptotics InnerProductSpace Topology MeasureTheory Metric

/-- Proposition 5.7 (b). -/
theorem prop_5_7_gradient (r₀ : ℝ) (hr₀ : 0 < r₀) (S : ℂ → ℝ)
    (h1h : HarmonicOnNhd S (halfDiskOpen r₀))
    (h1c : ContinuousOn S (halfDiskPunctured r₀))
    (h2c : ContinuousOn (fun t : ℝ => S t) (Ioo (-r₀) r₀))
    (h2b : ∃ M : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ M)
    (h3 : S =o[𝓝[halfDiskPunctured r₀] 0] fun z : ℂ => ‖z‖⁻¹)
    (ξ : ℝ) (hξ : ξ ∈ Ioo (0 : ℝ) 1)
    (h4 : ∃ C : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ C * |t| ^ ξ) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ y : ℝ, 0 < y → y < r₁ → ‖gradient S (I * y)‖ ≤ C * y ^ (ξ - 1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.prop_5_7_gradient r₀ hr₀ S h1h h1c h2c h2b h3 ξ hξ h4
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
