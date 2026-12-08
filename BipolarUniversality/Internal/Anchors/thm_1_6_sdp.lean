/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import Mathlib
public import BipolarUniversality.Internal.Thm16.SdpFinal

/-!
# Provider for `BipolarUniversality.thm_1_6_sdp`

Implementation module for the frozen anchor `BipolarUniversality/Frozen/Anchors/thm_1_6_sdp.lean`: the proof
`BipolarUniversality.Thm16.thm_1_6_sdp_proof` (the stable FCLT of `Infrastructure/StableFCLT/` fed by the sealed
`thm_1_9_vb`, `thm_1_9_vb_centered`; `Internal/Thm16/{Sdp,SdpFinal}.lean`).
-/

public section

namespace BipolarUniversality.Internal

theorem thm_1_6_sdp : type_of% @BipolarUniversality.Thm16.thm_1_6_sdp_proof :=
  @BipolarUniversality.Thm16.thm_1_6_sdp_proof

end BipolarUniversality.Internal
