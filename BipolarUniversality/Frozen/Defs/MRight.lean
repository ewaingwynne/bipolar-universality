/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Maps.Mnlr

/-! # `MRight`: maps with right boundary length `r`

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `M_r = ⋃_{n,ℓ} M_{n,ℓ,r}` (Definition 1.10): isomorphism classes of finite bipolar-oriented planar maps with
`r` right boundary edges, recorded with their size `n` and left boundary length `ℓ`. -/
def MRight (r : ℕ) : Type := Σ n ℓ : ℕ, Mnlr n ℓ r

end BipolarUniversality
