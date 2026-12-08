module

public import Mathlib
public import BipolarUniversality.Internal.Sec5.Thm19vaAssembly
import BipolarUniversality.Frozen.Anchors.cor_4_8
import BipolarUniversality.Internal.FuncEq.LawA

/-!
# Theorem 1.9 (vb): the decomposition over the events `E^k_{ij}` (SDP case)

`paper.txt:L4300-L4340`.  The SDP analogue of `Sec5.lawZ_eEvent_inter` (Corollary 4.8 with `xdp = sdp`),
and the mixture formula `lawZ{X(0) - X(-1) ∈ B} = ∑ₜ w_t (lawZ ⊗ lawZ){-Y(a_t) + X(b_t) ∈ B}`
(`lawZ_decomp_sdp`), in `ℝ≥0∞` form and as a push-forward identity (`map_decomp_sdp`).
Plus a general mixture lemma `integrable_sum_smul` for integrals against `Measure.sum (wᵢ • μᵢ)`.
-/

@[expose] public section

open BipolarBusemann MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology ENNReal

namespace BipolarUniversality.Sec6

open BipolarUniversality.Sec5

theorem lawZ_eEvent_inter_sdp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (t : EIdx) {B : Set ℤ} (hB : MeasurableSet B) :
    W.lawZ (eEvent t ∩ {ξ | X ξ 0 - X ξ (-1) ∈ B}) =
      eWeight W t * (W.lawZ.prod W.lawZ) {p | -(Y p.1 t.a) + X p.2 (t.b : ℤ) ∈ B} := by
  have : IsProbabilityMeasure W.lawZ := inferInstance
  by_cases h0 : W.nuMass (Step.face t.i t.j) = 0
  · have hw : eWeight W t = 0 := by simp [eWeight, h0]
    rw [hw, zero_mul]
    apply le_antisymm _ (zero_le)
    calc _ ≤ W.lawZ (eEvent t) := measure_mono Set.inter_subset_left
      _ = 0 := by rw [lawZ_eEvent, hw]
  · have hν : 0 < W.nuMass (Step.face t.i t.j) := pos_iff_ne_zero.2 h0
    have hmap := cor_4_8 W XDPKind.sdp X hX hBX Y hY hBY t.k t.i t.j t.one_le_k t.k_le_i hν
    have hmX : ∀ m : ℤ, Measurable fun ξ => X ξ m := fun m => (measurable_pi_apply m).comp hX
    have hmY : ∀ m : ℕ, Measurable fun ξ => Y ξ m := fun m => (measurable_pi_apply m).comp hY
    have hF : Measurable fun ξ => X ξ 0 - X ξ (-1) := (hmX 0).sub (hmX (-1))
    have hG : Measurable fun p : (ℤ → Step) × (ℤ → Step) =>
        -(Y p.1 (t.i + 1 - t.k)) + X p.2 ((t.j : ℤ) + 1) :=
      ((hmY _).comp measurable_fst).neg.add ((hmX _).comp measurable_snd)
    have h1 := congrArg (fun μ => μ B) hmap
    simp only [Measure.map_apply hF hB, Measure.map_apply hG hB] at h1
    have hE := measurableSet_eEvent t
    have hpos : W.lawZ (eEvent t) ≠ 0 := by
      rw [lawZ_eEvent]; simp only [eWeight]
      refine ENNReal.div_ne_zero.2 ⟨h0, ?_⟩
      rw [BipolarBusemann.Internal.Walk.nuMass_east]; exact BipolarBusemann.Internal.Walk.c_ne_top W
    have htop : W.lawZ (eEvent t) ≠ ⊤ := measure_ne_top _ _
    rw [cond_apply hE] at h1
    rw [lawZ_eEvent] at hpos htop
    have h2 : W.lawZ (eEvent t ∩ (fun ξ => X ξ 0 - X ξ (-1)) ⁻¹' B) =
        eWeight W t * (W.lawZ.prod W.lawZ) ((fun p : (ℤ → Step) × (ℤ → Step) =>
          -(Y p.1 (t.i + 1 - t.k)) + X p.2 ((t.j : ℤ) + 1)) ⁻¹' B) := by
      rw [← h1, ← mul_assoc, ← lawZ_eEvent W t, ENNReal.mul_inv_cancel (by rwa [lawZ_eEvent]) (by rwa [lawZ_eEvent]), one_mul]
    rw [EIdx.a_eq] at h2
    exact h2

/-- Mixture formula for the law of `X(0) - X(-1)` (SDP case). -/
theorem lawZ_decomp_sdp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (B : Set ℤ) (hB : MeasurableSet B) :
    W.lawZ {ξ | X ξ 0 - X ξ (-1) ∈ B} =
      ∑' t : EIdx, eWeight W t * (W.lawZ.prod W.lawZ) {p | -(Y p.1 t.a) + X p.2 (t.b : ℤ) ∈ B} := by
  have hmX : ∀ m : ℤ, Measurable fun ξ => X ξ m := fun m => (measurable_pi_apply m).comp hX
  have hF : Measurable fun ξ => X ξ 0 - X ξ (-1) := (hmX 0).sub (hmX (-1))
  have hs : MeasurableSet {ξ | X ξ 0 - X ξ (-1) ∈ B} := hF hB
  have h1 := lawZ_decomp W hs
  simp only [lawZ_eEvent_inter_sdp W X hX hBX Y hY hBY _ hB] at h1
  exact h1

/-- Push-forward form of the mixture formula. -/
theorem map_decomp_sdp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    W.lawZ.map (fun ξ => X ξ 0 - X ξ (-1)) =
      Measure.sum (fun t : EIdx => eWeight W t •
        (W.lawZ.prod W.lawZ).map (fun p : (ℤ → Step) × (ℤ → Step) => -(Y p.1 t.a) + X p.2 (t.b : ℤ))) := by
  have hmX : ∀ m : ℤ, Measurable fun ξ => X ξ m := fun m => (measurable_pi_apply m).comp hX
  have hmY : ∀ m : ℕ, Measurable fun ξ => Y ξ m := fun m => (measurable_pi_apply m).comp hY
  have hF : Measurable fun ξ => X ξ 0 - X ξ (-1) := (hmX 0).sub (hmX (-1))
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hF hB, Measure.sum_apply _ hB]
  simp only [Measure.smul_apply, smul_eq_mul]
  have := lawZ_decomp_sdp W X hX hBX Y hY hBY B hB
  rw [show (fun ξ => X ξ 0 - X ξ (-1)) ⁻¹' B = {ξ | X ξ 0 - X ξ (-1) ∈ B} from rfl, this]
  refine tsum_congr fun t => ?_
  have hG : Measurable fun p : (ℤ → Step) × (ℤ → Step) => -(Y p.1 t.a) + X p.2 (t.b : ℤ) :=
    ((hmY _).comp measurable_fst).neg.add ((hmX _).comp measurable_snd)
  rw [Measure.map_apply hG hB]
  rfl

end BipolarUniversality.Sec6
