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
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step_vec
public import BipolarUniversality.Frozen.Defs.charFunG
public import BipolarUniversality.Frozen.Defs.charFunH
public import BipolarUniversality.Frozen.Defs.EEvent
public import Mathlib
import BipolarUniversality.Internal.Anchors.prop_4_3_sdp

/-!
# Proposition 4.3 (functional equation, SDP case)

`paper.txt:L1677-1696`, PDF pp. 28-29 (Proposition 4.3, (4.6); the PDF carries the complex-conjugate bar on `H`, which the transcript `paper.txt` drops, ERRATA E-4).  Recall `ν` from (1.6).  There exists `r > 0` such that for `t ∈ (-r, r)`: `∑_{(i,j) ∈ 𝓘} ν(i,j) G(t)^j \overline{H}(t)^{-i} = 1` (4.6), where `G, H` are the SDP characteristic functions (4.2) of the increments `𝒳(1) - 𝒳(0)`, `𝒴(1) - 𝒴(0)`.
Same conventions and same added (strengthening) conjuncts as `prop_4_3_ldp`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.3, (4.6) (SDP): there is `r > 0` such that for all real `t` with `|t| < r`, `G(t) ≠ 0 ≠ H(t)`, the series
`∑_{(i,j) ∈ 𝓘} ν(i,j) G(t)^j conj(H(t))^{-i}` converges, and its sum is `1`. -/
theorem prop_4_3_sdp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, t ∈ Set.Ioo (-r) r →
      charFunG W XDPKind.sdp X (t : ℂ) ≠ 0 ∧ charFunH W XDPKind.sdp Y (t : ℂ) ≠ 0 ∧
      Summable (fun st : Step => ((W.nuMass st).toReal : ℂ) *
        (charFunG W XDPKind.sdp X (t : ℂ)) ^ st.vec.2 *
          (starRingEnd ℂ (charFunH W XDPKind.sdp Y (t : ℂ))) ^ (-st.vec.1)) ∧
      ∑' st : Step, ((W.nuMass st).toReal : ℂ) *
        (charFunG W XDPKind.sdp X (t : ℂ)) ^ st.vec.2 *
          (starRingEnd ℂ (charFunH W XDPKind.sdp Y (t : ℂ))) ^ (-st.vec.1) = 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.prop_4_3_sdp W X hX hBX Y hY hBY
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
