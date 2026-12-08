module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureDiagLawZ
public import BipolarBusemann.Frozen.Infinite.Vtx
public import BipolarBusemann.Frozen.Infinite.instQuiverVtx
public import BipolarUniversality.Internal.Sec8.Grading
public import BipolarUniversality.Internal.Sec8.AeDiag

/-!
# Lemma 8.1 (all directed paths between two vertices have the same length)

`paper.txt:L5034-5037`. Proof route: instead of the paper's induction on the finite maps `M⁰_{0,n}`
followed by stationarity and `a → -∞`, `b → ∞`, we grade the whole-plane map directly (the finite
induction is carried out once and for all on the KMSW state machine in `Height.lean`/`Run.lean`, for
the stages `m_{a,a+N}` appearing in the gluing relation of `Vtx`): for diagonal steps the height
`[(j, σ)] ↦ L(j) + σ` is well defined on `Vtx ξ` and increases by one along every edge, and almost
surely every step of `Z⁰` is diagonal.
-/

@[expose] public section

namespace BipolarUniversality.Sec8

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Lemma 8.1. -/
theorem lemma_8_1_proof (D : DiagWeights) :
    ∀ᵐ ξ ∂D.lawZ, ∀ (x y : Vtx ξ) (p q : Quiver.Path x y), p.length = q.length := by
  filter_upwards [ae_lawZ_diag D] with ξ hξ
  intro x y p q
  exact paths_length_eq ξ hξ p q

end BipolarUniversality.Sec8
