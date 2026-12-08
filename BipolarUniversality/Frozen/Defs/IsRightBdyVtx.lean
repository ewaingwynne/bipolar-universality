/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Maps.rightLen

/-!
# `IsRightBdyVtx`: vertices on the right boundary of a finite map

Corollary 1.11 third bullet, `paper.txt:L577-580`, PDF p. 10. Same convention as the frozen `rightLen` (Definition 2.2
of [BGW26a]): right boundary edges are the present backward darts on the external face.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open DirectedDistances.PlanarMap (DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

/-- `v` is an endpoint of a right boundary edge of `M` (a present backward dart on the external face). -/
def IsRightBdyVtx {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (v : MapVertex M) : Prop :=
  ∃ d : Fin N, M.IsOuter d ∧ ¬ M.missing d ∧ ¬ M.tail d ∧
    (dartTailVertex M d = v ∨ dartHeadVertex M d = v)

end BipolarUniversality
