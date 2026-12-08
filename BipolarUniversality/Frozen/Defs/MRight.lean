/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Maps.Mnlr

/-!
# `MRight`: maps with right boundary length `r`

Definition 1.10, `paper.txt:L540-541`, PDF p. 10: "`M_r` is the set of finite bipolar-oriented planar maps with `r`
right boundary edges". Formalized as the disjoint union `Σ n ℓ, M_{n,ℓ,r}` of the frozen classes `Mnlr n ℓ r`
(`n` edges, left boundary length `ℓ`, right boundary length `r`) of the dependency.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `M_r = ⋃_{n,ℓ} M_{n,ℓ,r}` (Definition 1.10): isomorphism classes of finite bipolar-oriented planar maps with
`r` right boundary edges, recorded with their size `n` and left boundary length `ℓ`. -/
def MRight (r : ℕ) : Type := Σ n ℓ : ℕ, Mnlr n ℓ r

end BipolarUniversality
