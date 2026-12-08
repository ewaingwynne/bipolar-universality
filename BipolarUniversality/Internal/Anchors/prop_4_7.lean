/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Internal.Section4.Lemma45Done2

/-!
# Provider for `BipolarUniversality.prop_4_7`

Proof from the internal `BipolarBusemann.Internal.Section4.lemma45` of the dependency.
-/

public section

namespace BipolarUniversality.Internal

open BipolarBusemann MeasureTheory ProbabilityTheory

theorem prop_4_7 (W : Weights) (xdp : XDPKind) (k : ℤ) :
    (∀ᵐ ξ ∂W.lawZ, (qSideMap true xdp true (shiftSeq ξ 0) k).isSome ∧
      (qSideMap true xdp false (shiftSeq ξ 0) k).isSome) ∧
    IndepFun (fun ξ => qSideMap true xdp true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap true xdp false (shiftSeq ξ 0) k) W.lawZ :=
  ⟨(BipolarBusemann.Internal.Section4.lemma45 W xdp true k).1,
   (BipolarBusemann.Internal.Section4.lemma45 W xdp true k).2.1⟩

end BipolarUniversality.Internal
