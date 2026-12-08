/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights_c
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.weight
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceMnlr
public import BipolarUniversality.Frozen.Defs.MRight

/-!
# `leftTiltedMass`: the unnormalized weight of (1.22)

(1.22), `paper.txt:L544-558`, PDF p. 10: `(ℓ(m) + 1) c^{s(m)} ∏_{a,b ≥ 1} (ω_{a,b})^{f_{a,b}(m)}`, where `s(m)` is the
number of edges (`n` for `m ∈ M_{n,ℓ,r}`), `ℓ(m)` the left boundary length and `f_{a,b}(m)` the number of inner
faces of type `(a,b)` (the frozen `weight`).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The unnormalized mass `(ℓ(m)+1) c^{s(m)} ∏ ω_{a,b}^{f_{a,b}(m)}` of (1.22). -/
noncomputable def leftTiltedMass (W : Weights) {r : ℕ} (m : MRight r) : ℝ≥0∞ :=
  ((m.2.1 : ℝ≥0∞) + 1) * W.c ^ m.1 * (weight W.ω m.2.2 : ℝ≥0∞)

end BipolarUniversality
