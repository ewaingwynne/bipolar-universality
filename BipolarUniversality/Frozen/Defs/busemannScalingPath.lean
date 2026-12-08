/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import DirectedDistances.Probability.SkorokhodFloorStep
public import DirectedDistances.Probability.WholeLineGlueLaw

/-!
# `busemannScalingPath`: the rescaled Busemann function `{k^{-2/d} X(⌊k t⌋)}_{t ∈ ℝ}`

Theorem 1.6, `paper.txt:L408-424`, PDF p. 8.  A real-valued càdlàg path on `ℝ`, i.e. a point of the whole-line càdlàg
space with the local Skorokhod metric (DLQG1 `WholeLineCadlag`).
-/

@[expose] public section

namespace BipolarUniversality

open DirectedDistances.Probability

/-- The rescaled floor path `t ↦ k^{-2/d} 𝒳(⌊k t⌋)` of Theorem 1.6, for a Busemann function `X : ℤ → ℤ` (`X k = 𝒳(k)`),
a real scale `k` and an exponent `d`, as an element of the whole-line càdlàg space. For `k < 1` the value is the junk path
for `max k 1` (so that the path is càdlàg for every `k`); only `k → ∞` is ever used. -/
noncomputable def busemannScalingPath (d : ℝ) (X : ℤ → ℤ) (k : ℝ) : WholeLineCadlag :=
  ⟨fun t => (max k 1) ^ (-(2 / d)) * (X ⌊max k 1 * t⌋ : ℝ),
    floorStep_isCadlag (fun j => (X j : ℝ)) _ (max k 1) (by positivity)⟩

end BipolarUniversality
