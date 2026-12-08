module

public import Mathlib
public import BipolarUniversality.Internal.Section7.CellSdpExitCore
public import BipolarUniversality.Internal.Section7.CellLdpUpper
public import BipolarUniversality.Internal.Section7.CellLdpUpperShift
public import BipolarUniversality.Internal.Section7.BusemannSup
public import BipolarUniversality.Internal.Section7.StepWalkTails
public import BipolarUniversality.Frozen.Anchors.prop_1_5
public import BipolarUniversality.Frozen.Defs.IsLowerBdyVtx
public import BipolarUniversality.Frozen.Defs.IsUpperBdyVtx
public import BipolarUniversality.Frozen.Defs.HasOutEdge
public import BipolarBusemann.Internal.Section4.Thm16East
public import BipolarBusemann.Internal.LocalLimit.ExhaustOsc
public import BipolarUniversality.Internal.FuncEq.Locality

/-!
# The SDP upper bound of Corollary 1.13, bullet 1, conditional on the boundary dictionary (packet S7-G)

`cellSdpUpper1_tail_of_dict`: if almost surely every cell vertex that is the tail of a future arrow is, in the plane,
a boundary vertex `x^n_m`, `-|UL| ≤ m ≤ 1 + |UR|`, of `M_{n,∞}` (the dictionary `hdict`), then for each `δ > 0`
there is `C > 1` such that for all `n ≥ 1`, with probability at least `1 - δ/3`, every lower-boundary vertex of
`M_{0,n}` with an outgoing edge has an upper-boundary vertex at SDP-distance at most `⌊C n^{1/d_S}⌋`.

Route ([BG25, Lemma 7.8], with the corrected last-exit argument): the boundary lengths are at most
`2 max_{j ≤ n} |Z_j| + 1` (Doob); the Busemann functions `X` and `X_n = X ∘ shiftZ n` are bounded by
`A k^{2/d_S}` on `[-k, k]`, `k = 2⌊a √n⌋ + 1` (`busemannSup_sdp`); on that event `sdpExit_core_of_dict_tail` bounds the
distance by `4 A k^{2/d_S}`.  Four failure events of probability `δ/12` each.
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory ProbabilityTheory Filter
open BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant
open BipolarBusemann.Internal.LocalLimit.Exhaust BipolarUniversality.Thm16
open BipolarUniversality.FuncEq

/-- **SDP upper bound, bullet 1 of Corollary 1.13, with future-tail witnesses, conditional on the boundary
dictionary.** -/
theorem cellSdpUpper1_tail_of_dict (W : Weights) (δ : ℝ) (hδ : 0 < δ)
    (hdict : ∀ᵐ ξ ∂W.lawZ, ∀ n : ℕ, ∀ v t : ℕ, n < t → v < (stage ξ 0 n).nv →
      endId (shiftSeq ξ 0) t false = v →
      ∃ m : ℤ, -((stage ξ 0 n).UL.length : ℤ) ≤ m ∧ m ≤ 1 + ((stage ξ 0 n).UR.length : ℤ) ∧
        ∃ a : ℕ, xk (shiftSeq ξ (n : ℤ)) m = some a ∧
          planeVtxOf ξ (n : ℤ) (hpOf (shiftSeq ξ (n : ℤ)) a) =
            planeCast ξ {t : ℤ | 0 ≤ t} {t : ℤ | (n : ℤ) ≤ t}
              (planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) v))) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n → ∃ G : Set (ℤ → Step), MeasurableSet G ∧
      1 - δ / 3 ≤ W.lawZ.real G ∧ ∀ᵐ ξ ∂W.lawZ, ξ ∈ G →
        ∀ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 →
          HasOutEdge (stage ξ 0 n) x.1 →
          ∃ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 ∧
            SdpFutureTail (shiftSeq ξ 0) n y.1 ∧
            XDPKind.sdp.dist x y ≤
              (((⌊C * (n : ℝ) ^ (1 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨X, hXm, hXB⟩ := (prop_1_5 W XDPKind.sdp).2
  obtain ⟨σL, hσL, hmaxL⟩ := lawN_maximal_L W
  obtain ⟨σR, hσR, hmaxR⟩ := lawN_maximal_R W
  obtain ⟨A, hA1, hAk⟩ := busemannSup_sdp W X hXm hXB (δ / 12) (by positivity)
  obtain ⟨hα0, hα1⟩ := alpha_S_mem W
  set d : ℝ := dS (gammaOf W) with hd
  have hd0 : 0 < d := by linarith
  set a : ℝ := max 1 (√(12 * (σL + σR) / δ)) with ha
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha0 : 0 < a := by linarith
  have ha2 : 12 * (σL + σR) / δ ≤ a ^ 2 := by
    have h1 : 0 ≤ 12 * (σL + σR) / δ := by positivity
    have h2 : √(12 * (σL + σR) / δ) ≤ a := le_max_right _ _
    calc 12 * (σL + σR) / δ = (√(12 * (σL + σR) / δ)) ^ 2 := (Real.sq_sqrt h1).symm
      _ ≤ a ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  have hσa : ∀ σ : ℝ, 0 ≤ σ → σ ≤ σL + σR → σ / a ^ 2 ≤ δ / 12 := by
    intro σ h0 h1
    rw [div_le_iff₀ (by positivity)]
    have : 12 * (σL + σR) ≤ δ * a ^ 2 := by
      rw [div_le_iff₀ hδ] at ha2; nlinarith
    nlinarith
  set C : ℝ := max 2 (4 * A * (3 * a) ^ (2 / d)) with hC
  have hC2 : 2 ≤ C := le_max_left _ _
  refine ⟨C, by linarith, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set s : ℝ := √(n : ℝ) with hs
  have hs1 : 1 ≤ s := by
    rw [hs]; exact Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hs0 : 0 < s := by linarith
  set m : ℕ := ⌊a * s⌋₊ with hm
  have hm1 : 1 ≤ m := Nat.le_floor (by simp only [Nat.cast_one]; nlinarith)
  have hmle : (m : ℝ) ≤ a * s := Nat.floor_le (by positivity)
  set K : ℕ := 2 * m + 1 with hK
  have hK1 : 1 ≤ K := by omega
  set c : ℝ := A * (K : ℝ) ^ (2 / d) with hc
  -- the four bad events
  set E1 : Set (ℤ → Step) := {ξ | ∃ k, k ≤ n ∧ a * s ≤ |(((ZwalkN (shiftSeq ξ 0) k).1 : ℤ) : ℝ)|} with hE1
  set E2 : Set (ℤ → Step) := {ξ | ∃ k, k ≤ n ∧ a * s ≤ |(((ZwalkN (shiftSeq ξ 0) k).2 : ℤ) : ℝ)|} with hE2
  set G : Set (ℤ → Step) := {ξ | ∀ l : ℤ, -(K : ℤ) ≤ l → l ≤ K → |((X ξ l : ℤ) : ℝ)| ≤ c} with hG
  have hE1m : MeasurableSet {ζ : ℕ → Step | ∃ k, k ≤ n ∧ a * s ≤ |(((ZwalkN ζ k).1 : ℤ) : ℝ)|} :=
    measurableSet_walk_event Prod.fst measurable_fst _ n
  have hE2m : MeasurableSet {ζ : ℕ → Step | ∃ k, k ≤ n ∧ a * s ≤ |(((ZwalkN ζ k).2 : ℤ) : ℝ)|} :=
    measurableSet_walk_event Prod.snd measurable_snd _ n
  have hE1m' : MeasurableSet E1 := (measurable_shiftSeq 0) hE1m
  have hE2m' : MeasurableSet E2 := (measurable_shiftSeq 0) hE2m
  have hP1 : W.lawZ.real E1 ≤ δ / 12 := by
    have := real_preimage_eq (measurable_shiftSeq 0) (zl_map_shift0 W) hE1m
    have h2 : W.lawZ.real E1 = W.lawN.real {ζ : ℕ → Step | ∃ k, k ≤ n ∧ a * s ≤ |(((ZwalkN ζ k).1 : ℤ) : ℝ)|} := this
    rw [h2]
    exact (hmaxL a ha0 n hn).trans (hσa σL hσL (by linarith))
  have hP2 : W.lawZ.real E2 ≤ δ / 12 := by
    have := real_preimage_eq (measurable_shiftSeq 0) (zl_map_shift0 W) hE2m
    have h2 : W.lawZ.real E2 = W.lawN.real {ζ : ℕ → Step | ∃ k, k ≤ n ∧ a * s ≤ |(((ZwalkN ζ k).2 : ℤ) : ℝ)|} := this
    rw [h2]
    exact (hmaxR a ha0 n hn).trans (hσa σR hσR (by linarith))
  have hGm : MeasurableSet G := by
    have e : G = ⋂ l : ℤ, ⋂ (_ : -(K : ℤ) ≤ l), ⋂ (_ : l ≤ K), {ξ | |((X ξ l : ℤ) : ℝ)| ≤ c} := by
      ext ξ; simp [hG]
    rw [e]
    refine MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (continuous_abs.measurable.comp
      ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp ((measurable_pi_iff.mp hXm) l)))
      measurable_const
  have hP3 : W.lawZ.real Gᶜ ≤ δ / 12 := by
    rw [probReal_compl_eq_one_sub hGm]
    have := hAk K hK1
    linarith
  have hP4 : W.lawZ.real ((shiftZ n) ⁻¹' Gᶜ) ≤ δ / 12 := by
    rw [real_preimage_eq (measurable_shiftZ n) (lawZ_map_shiftZ W n) hGm.compl]
    exact hP3
  set T : Set (ℤ → Step) := E1 ∪ E2 ∪ Gᶜ ∪ (shiftZ n) ⁻¹' Gᶜ with hT
  have hPT : W.lawZ.real T ≤ δ / 3 := by
    have h1 := measureReal_union_le (μ := W.lawZ) (E1 ∪ E2 ∪ Gᶜ) ((shiftZ n) ⁻¹' Gᶜ)
    have h2 := measureReal_union_le (μ := W.lawZ) (E1 ∪ E2) Gᶜ
    have h3 := measureReal_union_le (μ := W.lawZ) E1 E2
    linarith
  have hKle : (K : ℝ) ≤ 3 * (a * s) := by
    have : (K : ℝ) = 2 * m + 1 := by rw [hK]; push_cast; ring
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    rw [this]; linarith
  have hce : 4 * c ≤ C * (n : ℝ) ^ (1 / d) := by
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have h1 : (K : ℝ) ^ (2 / d) ≤ (3 * (a * s)) ^ (2 / d) :=
      Real.rpow_le_rpow hK0 hKle (by positivity)
    have h2 : (3 * (a * s)) ^ (2 / d) = (3 * a) ^ (2 / d) * (n : ℝ) ^ (1 / d) := by
      rw [show 3 * (a * s) = (3 * a) * s by ring, Real.mul_rpow (by positivity) hs0.le, hs,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]
      congr 2
      field_simp
    have h3 : 4 * A * (3 * a) ^ (2 / d) ≤ C := le_max_right _ _
    have hnn : 0 ≤ (n : ℝ) ^ (1 / d) := Real.rpow_nonneg hn0.le _
    calc 4 * c = 4 * A * (K : ℝ) ^ (2 / d) := by rw [hc]; ring
      _ ≤ 4 * A * ((3 * a) ^ (2 / d) * (n : ℝ) ^ (1 / d)) := by
          rw [← h2]; gcongr
      _ = (4 * A * (3 * a) ^ (2 / d)) * (n : ℝ) ^ (1 / d) := by ring
      _ ≤ C * (n : ℝ) ^ (1 / d) := by gcongr
  have hc0 : 0 ≤ c := by positivity
  have hle : 4 * ⌊c⌋₊ ≤ ⌊C * (n : ℝ) ^ (1 / d)⌋₊ := by
    refine Nat.le_floor ?_
    have := Nat.floor_le hc0
    push_cast
    linarith
  have hTm : MeasurableSet T :=
    (((hE1m'.union hE2m').union hGm.compl).union ((measurable_shiftZ n) hGm.compl))
  have hsub : ∀ᵐ ξ ∂W.lawZ, ξ ∈ Tᶜ → ∀ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 →
          HasOutEdge (stage ξ 0 n) x.1 →
          ∃ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 ∧
            SdpFutureTail (shiftSeq ξ 0) n y.1 ∧
            XDPKind.sdp.dist x y ≤
              (((⌊C * (n : ℝ) ^ (1 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    filter_upwards [ae_oscZ W, hXB, ae_shiftZ W n hXB, ae_east_admissible W,
      ae_shiftZ W n (ae_east_admissible W), ae_futureOnlyFrom_xk W, hdict] with
      ξ hO hBX hBXn hadm0 hadmn hFut hD hξ
    simp only [hT, Set.mem_compl_iff, Set.mem_union, not_or, hE1, hE2, Set.mem_ofPred_eq,
      not_exists, not_and, not_le, Set.mem_preimage, not_not, hG] at hξ
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hξ
    have hbL : ∀ j ≤ n, |(ZwalkN (shiftSeq ξ 0) j).1| ≤ (m : ℤ) :=
      fun j hj => abs_le_floor_of (h1 j hj).le
    have hbR : ∀ j ≤ n, |(ZwalkN (shiftSeq ξ 0) j).2| ≤ (m : ℤ) :=
      fun j hj => abs_le_floor_of (h2 j hj).le
    obtain ⟨hLL, hLR, hUL, hUR⟩ :=
      stageN_boundary_length_le (shiftSeq ξ 0) n (K₁ := m) (K₂ := m) hbL hbR
    have hBXn' : BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ (n : ℤ))
        (xk (shiftSeq ξ (n : ℤ))) (fun k => X (shiftZ n ξ) k.1) := by
      rw [cellUp_shiftSeq_shiftZ] at hBXn; exact hBXn
    have hadmn' : ∀ u : ℤ → HalfPlane (shiftSeq ξ (n : ℤ)),
        (∀ k : ℤ, xk (shiftSeq ξ (n : ℤ)) k = some (hpNat (u k))) →
        Admissible Set.univ u (seqOf (shiftSeq ξ (n : ℤ)) (eastVtx (shiftSeq ξ (n : ℤ)))) := by
      rw [cellUp_shiftSeq_shiftZ] at hadmn; exact hadmn
    have hcore := sdpExit_core_of_dict_tail (ξ := ξ) n (hL_of_oscZ hO) (hR_of_oscZ hO) (fun l => X ξ l)
      (fun l => X (shiftZ n ξ) l) hBX hBXn' hadm0 hadmn' hFut (K := K) (B := ⌊c⌋₊)
      (by show (stageN (shiftSeq ξ 0) n).LL.length ≤ K; omega)
      (by show (stageN (shiftSeq ξ 0) n).LR.length ≤ K; omega)
      (by show (stageN (shiftSeq ξ 0) n).UL.length ≤ K; omega)
      (by show 1 + (stageN (shiftSeq ξ 0) n).UR.length ≤ K; omega)
      (fun l hl1 hl2 => abs_le_floor_of (h3 l hl1 hl2))
      (fun l hl1 hl2 => abs_le_floor_of (h4 l hl1 hl2)) (hD n)
    intro x hxl hxo
    obtain ⟨y, hyU, hyT, hy⟩ := hcore x hxl hxo
    exact ⟨y, hyU, hyT, hy.trans (by exact_mod_cast hle)⟩
  refine ⟨Tᶜ, hTm.compl, ?_, hsub⟩
  rw [probReal_compl_eq_one_sub hTm]
  linarith

/-- **SDP upper bound, bullet 1 of Corollary 1.13, conditional on the boundary dictionary.** -/
theorem cellSdpUpper1_of_dict (W : Weights) (δ : ℝ) (hδ : 0 < δ)
    (hdict : ∀ᵐ ξ ∂W.lawZ, ∀ n : ℕ, ∀ v t : ℕ, n < t → v < (stage ξ 0 n).nv →
      endId (shiftSeq ξ 0) t false = v →
      ∃ m : ℤ, -((stage ξ 0 n).UL.length : ℤ) ≤ m ∧ m ≤ 1 + ((stage ξ 0 n).UR.length : ℤ) ∧
        ∃ a : ℕ, xk (shiftSeq ξ (n : ℤ)) m = some a ∧
          planeVtxOf ξ (n : ℤ) (hpOf (shiftSeq ξ (n : ℤ)) a) =
            planeCast ξ {t : ℤ | 0 ≤ t} {t : ℤ | (n : ℤ) ≤ t}
              (planeVtxOf ξ 0 (hpOf (shiftSeq ξ 0) v))) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n →
      1 - δ / 3 ≤ W.lawZ.real {ξ : ℤ → Step |
        ∀ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 →
          HasOutEdge (stage ξ 0 n) x.1 →
          ∃ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 ∧
            XDPKind.sdp.dist x y ≤
              (((⌊C * (n : ℝ) ^ (1 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)} := by
  obtain ⟨C, hC1, hC⟩ := cellSdpUpper1_tail_of_dict W δ hδ hdict
  refine ⟨C, hC1, fun n hn => ?_⟩
  obtain ⟨G, -, hG, hGae⟩ := hC n hn
  refine hG.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [hGae] with ξ hξ hξG
  intro x hxl hxo
  obtain ⟨y, hyU, -, hy⟩ := hξ hξG x hxl hxo
  exact ⟨y, hyU, hy⟩

end BipolarUniversality.Section7
