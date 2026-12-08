/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Thm16.LdpFinal

/-!
# Provider for `BipolarUniversality.thm_1_6_ldp`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/thm_1_6_ldp.lean`: the proof
`BipolarUniversality.Thm16.thm_1_6_ldp_proof` (the stable FCLT of `Infrastructure/StableFCLT/` fed by the tail
asymptotics of the sealed `thm_1_9_va`; `Internal/Thm16/{Ldp,LdpFinal}.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem thm_1_6_ldp : type_of% @BipolarUniversality.Thm16.thm_1_6_ldp_proof :=
  @BipolarUniversality.Thm16.thm_1_6_ldp_proof

end BipolarUniversality.Internal
