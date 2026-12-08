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
import BipolarUniversality.Internal.Anchors.prop_4_3_ldp

/-!
# Proposition 4.3 (functional equation, LDP case)

`paper.txt:L1677-1696`, PDF pp. 28-29 (Proposition 4.3, (4.5); the PDF carries the complex-conjugate bar on `G`, which the transcript `paper.txt` drops, ERRATA E-4).  Recall `ν` from (1.6).  There exists `r > 0` such that for `t ∈ (-r, r)`: `∑_{(i,j) ∈ 𝓘} ν(i,j) \overline{G}(t)^j H(t)^{-i} = 1` (4.5), where `G, H` are the LDP characteristic functions (4.1) of the increments `𝒳(1) - 𝒳(0)`, `𝒴(1) - 𝒴(0)`.
`(i,j)` ranges over the steps `Step`, with `Step.vec = (i,j)` (`east = (1,-1)`, `face x y = (-x,y)`); powers are integer powers in `ℂ`.
Conjuncts added for meaningfulness (strengthenings, not hypotheses): `G(t) ≠ 0`, `H(t) ≠ 0` for `|t| < r` (so that the negative powers are the paper's) and summability of the series (so that the `tsum` is the paper's convergent sum). The constant `r` depends on `Ω` and XDP only (and the chosen versions, which agree almost surely).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.3, (4.5) (LDP): there is `r > 0` such that for all real `t` with `|t| < r`, `G(t) ≠ 0 ≠ H(t)`, the series
`∑_{(i,j) ∈ 𝓘} ν(i,j) conj(G(t))^j H(t)^{-i}` converges, and its sum is `1`. -/
theorem prop_4_3_ldp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, t ∈ Set.Ioo (-r) r →
      charFunG W XDPKind.ldp X (t : ℂ) ≠ 0 ∧ charFunH W XDPKind.ldp Y (t : ℂ) ≠ 0 ∧
      Summable (fun st : Step => ((W.nuMass st).toReal : ℂ) *
        (starRingEnd ℂ (charFunG W XDPKind.ldp X (t : ℂ))) ^ st.vec.2 *
          (charFunH W XDPKind.ldp Y (t : ℂ)) ^ (-st.vec.1)) ∧
      ∑' st : Step, ((W.nuMass st).toReal : ℂ) *
        (starRingEnd ℂ (charFunG W XDPKind.ldp X (t : ℂ))) ^ st.vec.2 *
          (charFunH W XDPKind.ldp Y (t : ℂ)) ^ (-st.vec.1) = 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact BipolarUniversality.Internal.prop_4_3_ldp W X hX hBX Y hY hBY
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end BipolarUniversality
-- FROZEN_ANCHOR_SUFFIX_END
