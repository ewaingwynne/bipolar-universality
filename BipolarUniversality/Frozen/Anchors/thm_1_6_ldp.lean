/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dL
public import BipolarUniversality.Frozen.Defs.dS
public import BipolarUniversality.Frozen.Defs.skL
public import BipolarUniversality.Frozen.Defs.skS
public import BipolarUniversality.Frozen.Defs.IsStrictStableLaw
public import BipolarUniversality.Frozen.Defs.IsNegStableSubordinatorLaw
public import BipolarUniversality.Frozen.Defs.IsSpectrallyPositiveStableLaw
public import BipolarUniversality.Frozen.Defs.busemannScalingPath
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureLawZ
public import Mathlib
import BipolarUniversality.Internal.Anchors.thm_1_6_ldp

/-!
# Theorem 1.6, LDP case: scaling limit of the Busemann function

`paper.txt:L406-424`, PDF p. 8 (Theorem 1.6, first bullet; proof `paper.txt:L516-523`, PDF p. 9).  For `γ ∈ (0, √2)` and `ρ ∈ (-1, 0)` as in (1.9)-(1.10), as `k → ∞` the process `{k^{-2/d_L} 𝒳(⌊kt⌋)}_{t ∈ ℝ}` converges in law, in the local Skorokhod topology on `ℝ`, to a process `X : ℝ → ℝ` such that `-X|[0,∞)` is a `d_L/2`-stable subordinator and `X(-·)|[0,∞)` is a `d_L/2`-stable Lévy process with skewness `-sk_L`, independent of `X|[0,∞)`; all stable processes are strictly stable.
Conventions fixed by this statement (see `review/approvals/M2-surface-A.md`): "the local Skorokhod topology on ℝ" is the
DLQG1 whole-line càdlàg space `WholeLineCadlag` with its local `J₁` metric; the limit process `X` is described by the laws
`μR` of `X|[0,∞)` and `μL` of the right-continuous reversal `s ↦ X((-s)-)` of `X|(-∞,0]` (DLQG1 `wholeLineGlueZero`), which
are independent (product measure); stable laws are specified by the characteristic exponent (`IsStrictStableLaw`), the
scales are existentially quantified (the paper does not name them), `k → ∞` runs over real `k`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory Filter DirectedDistances.Probability
open scoped Topology

/-- Theorem 1.6 (LDP). For every measurable version `X` of the Busemann function of Proposition 1.5 (LDP), the rescaled
Busemann function `{k^{-2/d_L} X(⌊k t⌋)}_{t ∈ ℝ}` converges in law, as `k → ∞`, to the process glued at `0` from two
independent halves: `X|[0,∞)` of law `μR` (the negative of a `d_L/2`-stable subordinator) and the reversal of `X|(-∞,0]` of
law `μL` (a strictly `d_L/2`-stable Lévy process with skewness `-sk_L`), with `γ = gammaOf W`. -/
theorem thm_1_6_ldp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ (cR cL : ℝ) (μR μL : ProbabilityMeasure CadlagLocalZero),
      IsNegStableSubordinatorLaw (dL (gammaOf W) / 2) cR μR ∧
      IsStrictStableLaw (dL (gammaOf W) / 2) cL (-skL (gammaOf W)) μL ∧
      TendstoInDistribution
        (fun (k : ℝ) (ξ : ℤ → Step) => busemannScalingPath (dL (gammaOf W)) (X ξ) k) atTop
        wholeLineGlueZero (fun _ => W.lawZ)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.thm_1_6_ldp W X hX hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
