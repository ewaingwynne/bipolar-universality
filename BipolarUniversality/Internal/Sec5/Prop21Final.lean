/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.Sec5.Prop21
public import BipolarUniversality.Internal.Lemma53.Final
public import BipolarUniversality.Frozen.Anchors.prop_4_3_ldp

/-!
# Proposition 2.1 (assembly)

`prop_2_1_proof`: the conditional `Sec5.prop_2_1_of_funceq_lemma53` applied to the sealed functional equation
`prop_4_3_ldp` and to Lemma 5.3 (`Lemma53.lemma_5_3_bound`).
-/

public section

namespace BipolarUniversality.Sec5

open BipolarBusemann MeasureTheory Filter Asymptotics
open scoped Topology

theorem prop_2_1_proof (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∃ cℓ : ℝ, 0 < cℓ ∧
      ((fun y : ℝ => laplacePsi W XDPKind.ldp X y -
          (1 - ((cℓ * y ^ (dL (gammaOf W) / 2) : ℝ) : ℂ))) =o[𝓝[>] 0] fun y : ℝ => y ^ (dL (gammaOf W) / 2)) ∧
      ((fun y : ℝ => laplacePhi W XDPKind.ldp Y y -
          (1 - (((W.sigmaR / W.sigmaL) * cℓ * y ^ (dL (gammaOf W) / 2) : ℝ) : ℂ))) =o[𝓝[>] 0]
        fun y : ℝ => y ^ (dL (gammaOf W) / 2)) :=
  Sec5.prop_2_1_of_funceq_lemma53 W X hX hBX Y hY hBY
    (BipolarUniversality.prop_4_3_ldp W X hX hBX Y hY hBY) (Lemma53.lemma_5_3_bound W X hX hBX)

end BipolarUniversality.Sec5
