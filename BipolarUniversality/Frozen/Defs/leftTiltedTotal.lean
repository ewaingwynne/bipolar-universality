/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.leftTiltedMass

/-!
# `leftTiltedTotal`: the normalizing constant `C̃_r` of (1.22)

`paper.txt:L556-564`, PDF p. 10: `C̃_r` is the total unnormalized mass.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `C̃_r = ∑_{m ∈ M_r} (ℓ(m)+1) c^{s(m)} ∏ ω_{a,b}^{f_{a,b}(m)}`. -/
noncomputable def leftTiltedTotal (W : Weights) (r : ℕ) : ℝ≥0∞ := ∑' m : MRight r, leftTiltedMass W m

end BipolarUniversality
