module

public import Mathlib
public import BipolarUniversality.Internal.Section7.Cor73Iso
public import BipolarUniversality.Internal.Section7.HatLdpLowerQuad
public import BipolarUniversality.Internal.Section7.HatLdpLowerSink
public import BipolarBusemann.Internal.CutGlue.GeodesicBasic
public import BipolarBusemann.Internal.KMSW.QIsQ
public import BipolarBusemann.Internal.KMSW.QExtraFace
public import BipolarBusemann.Internal.KMSW.Props
public import BipolarBusemann.Internal.Infinite.EmbRun
public import BipolarBusemann.Frozen.Geodesic.geodLen_opt

/-!
# Section 7: stage versus class for hat stages (Cor 7.3, bullets 1 to 3)

For a hat stage `s = stageN ζ k` (`hatTauR r ζ = k + 1`, `L̂ ≥ 0`, `R̂` unbounded below) representing a class
`c`, the root `endId ζ 0 false` and the sink `endId ζ k true` correspond to the source and the sink of any
representative.  Hence `geodLen? X c = some h` with `h` the stage distance from root to sink
(`hat_class_geod`), and a stage pair (root, `LR` head) with `SDP ≥ N` gives, for every representative `M`,
a source and a right boundary vertex of `M` with `SDP ≥ N` (`hat_class_bullet3`).
-/

open DirectedDistances.PlanarMap (CombinatorialMap DirectedMapWithMissing MapVertex dartTailVertex
  dartHeadVertex mapQuiver)

@[expose] public section

namespace BipolarUniversality.Section7

open BipolarBusemann KState BipolarBusemann.Internal.Section4 BipolarUniversality

theorem stageN_head_ne_root {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) (k : ℕ) :
    ∀ e < (stageN ζ k).E.length, ((stageN ζ k).edge e).head ≠ endId ζ 0 false := by
  intro e he
  rw [← srcVtx_eq_root hL k]
  have hs := good_stageN ζ k
  have hq : QExtra (stageN ζ k) := by rw [stageN_eq_runSteps]; exact qExtra_runSteps _
  exact head_ne_a0 hs hq he

theorem stageN_tail_ne_sink {ζ : ℕ → Step} {r k : ℕ} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (hr : 1 ≤ r)
    (hk : hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞)) :
    ∀ e < (stageN ζ k).E.length, ((stageN ζ k).edge e).tail ≠ endId ζ k true := by
  intro e he
  have hs := good_stageN ζ k
  have hUR := hat_ur_nil hR hr hk
  have : endId ζ k true = tz (stageN ζ k) := by
    simp [tz, urV, hUR, endId]
  rw [this]
  exact tail_ne_tz hs he

theorem endId_lt_stage (ζ : ℕ → Step) (k : ℕ) (σ : Bool) : endId ζ k σ < (stageN ζ k).nv := by
  have hs := good_stageN ζ k
  have h1 := hs.inv.wf.edge_lt (hs.inv.wf.lt (stageN ζ k).active (by simp [hs.inv.wf.active_mem]))
  unfold endId; cases σ <;> simp [h1.1, h1.2]

theorem endId_zero_lt_stage (ζ : ℕ → Step) (k : ℕ) : endId ζ 0 false < (stageN ζ k).nv := by
  have h0 : endId ζ 0 false = 0 := by
    simp [endId, stageN, KState.init, KState.active, KState.edge]
  rw [h0]
  have hs := good_stageN ζ k
  have := hs.inv.nv2
  omega

/-- On a hat stage representing `c`, `geodLen? X c` is the stage distance from the root to the sink. -/
theorem hat_class_geod {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {r k : ℕ} (hr : 1 ≤ r)
    (hk : hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞)) {n ℓ r' : ℕ} {c : Mnlr n ℓ r'}
    (hc : KReps (stageN ζ k) c) (X : XDPKind) :
    ∃ h : ℕ, geodLen? X c = some h ∧
      ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → y.1 = endId ζ k true →
        X.dist x y = (((h : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨M, rfl, ⟨K⟩⟩ := hc
  obtain ⟨h, hgl, -, σ, τ, hσ, hτ, hd⟩ := CutGlue.geodLen?_eq_some_length X M
  refine ⟨h, hgl, fun x y hx hy => ?_⟩
  have hs := good_stageN ζ k
  have hM := M.2.1.noMissing
  have hxs := cor73_isSourceV hs hM K x (fun e he => by rw [hx]; exact stageN_head_ne_root hL k e he)
  have hys := cor73_isSinkV hs hM K y
    (fun e he => by rw [hy]; exact stageN_tail_ne_sink hR hr hk e he)
  obtain ⟨s0, -, hu⟩ := M.2.1.exists_source
  obtain ⟨t0, -, hu'⟩ := M.2.1.exists_sink
  have e1 : cor73Vtx hs hM K x = σ := (hu _ hxs).trans (hu σ hσ).symm
  have e2 : cor73Vtx hs hM K y = τ := (hu' _ hys).trans (hu' τ hτ).symm
  rw [← cor73Vtx_dist hs hM K, e1, e2]
  exact hd

/-- Bullet 3 of Cor 7.3 for a hat stage: a root / `LR`-head pair with large `SDP` gives, for every
representative of the class, a source and a right boundary vertex of the representative. -/
theorem hat_class_bullet3 {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1) {k : ℕ}
    {n ℓ r' : ℕ} {c : Mnlr n ℓ r'} (hc : KReps (stageN ζ k) c) {N : ℕ}
    (hxy : ∃ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false ∧ IsLRHeadVtx (stageN ζ k) y.1 ∧
      (((N : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.sdp.dist x y) :
    ∀ M : Rep n ℓ r', Quotient.mk (isoSetoid n ℓ r') M = c →
      ∃ s y : DirectedDistances.PlanarMap.MapVertex M.1, IsSourceV M.1 s ∧ IsRightBdyVtx M.1 y ∧
        (((N : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.sdp.dist s y := by
  intro M hM
  obtain ⟨M0, hM0, ⟨K0⟩⟩ := hc
  obtain ⟨x, y, hx, hy, hd⟩ := hxy
  have hs := good_stageN ζ k
  obtain ⟨D⟩ := Quotient.exact (hM0.trans hM.symm)
  have K := kiso_of_diso hs K0 D
  have hMm := M.2.1.noMissing
  refine ⟨cor73Vtx hs hMm K x, cor73Vtx hs hMm K y, ?_, cor73_isRightBdyVtx hs hMm K y hy, ?_⟩
  · exact cor73_isSourceV hs hMm K x (fun e he => by rw [hx]; exact stageN_head_ne_root hL k e he)
  · rw [cor73Vtx_dist hs hMm K]; exact hd

end BipolarUniversality.Section7
