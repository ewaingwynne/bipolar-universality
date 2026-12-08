module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatTransfer
public import BipolarUniversality.Internal.Section7.CellSdpLower
public import BipolarUniversality.Internal.Section7.CellReach

/-!
# Section 7: Lemma 7.7, the SDP lower bound for the hat cell

`paper.txt` ([BG25, Lemma 7.12]).  `hat_sdp_pair` is the deterministic core: the hat right boundary has exactly
`r` edges, so for a hat left-right head `x_j` (`1 ≤ j ≤ r`) the hat cell is carried by the dictionary `DictB`
into the half-plane, and `SDP_{M̂}(x̂_0, ŷ) ≥ -X(j)` (`sdp_busemann_le_length`).  `lemma_7_7` combines this with
the regularity of `0` (`sdpRegular`) and the transfer `hat_lawZ_le`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open Quiver BipolarBusemann BipolarBusemann.Internal.Section4 BipolarUniversality
open BipolarBusemann.Internal.Quadrant BipolarBusemann.Internal.LocalLimit
  BipolarBusemann.Internal.LocalLimit.Exhaust
open MeasureTheory ProbabilityTheory Filter
open BipolarUniversality.Sec7Base BipolarUniversality.Walk7 BipolarBusemann.Lemma218

/-- **Deterministic core of Lemma 7.7**: if `x_j` is a hat left-right head (`1 ≤ j ≤ r`) and `a ≤ -X(j)`, then
the hat cell `M̂^(r)` contains a pair `(x̂₀, ŷ)` with `SDP ≥ ⌈a⌉`. -/
theorem hat_sdp_pair {ξ : ℤ → Step} (X : (ℤ → Step) → ℤ → ℤ)
    (hO : OscZ ξ)
    (hBξ : BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (hadm : ∀ u : ℤ → HalfPlane (shiftSeq ξ 0),
      (∀ k : ℤ, xk (shiftSeq ξ 0) k = some (hpNat (u k))) →
      Admissible Set.univ u (seqOf (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0))))
    {r j : ℕ} (hr : 1 ≤ r) (hj1 : 1 ≤ j) (hjr : j ≤ r) {a : ℝ} (h : a ≤ -((X ξ (j : ℤ) : ℤ) : ℝ)) :
    ∃ k : ℕ, hatTauR r (Zhat (shiftSeq ξ 0)) = ((k + 1 : ℕ) : ℕ∞) ∧
      ∃ x y : StageVtx (stageN (Zhat (shiftSeq ξ 0)) k),
        x.1 = endId (Zhat (shiftSeq ξ 0)) 0 false ∧ IsLRHeadVtx (stageN (Zhat (shiftSeq ξ 0)) k) y.1 ∧
          (((⌈a⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.dist XDPKind.sdp x y := by
  set ω := shiftSeq ξ 0 with hω
  have hL := hL_of_oscZ hO
  have hR := hR_of_oscZ hO
  have hRz := hR_Zhat hL hR
  obtain ⟨u, hu, hU⟩ := hBξ
  have hu' : ∀ k : ℤ, xk ω k = some (hpNat (u k)) := fun k => hu k (Set.mem_univ k)
  have hw := hadm u hu'
  -- hat time
  have hτ := hatTauR_eq_eta hRz r hr
  have h3 := eta_eq hRz r
  have hpos : 1 ≤ eta (Zhat ω) r := by
    by_contra hc
    have h0 : eta (Zhat ω) r = 0 := by omega
    rw [h0] at h3
    simp [Rw2, ZwalkN] at h3
    omega
  obtain ⟨k, hk⟩ : ∃ k, eta (Zhat ω) r = k + 1 := ⟨eta (Zhat ω) r - 1, by omega⟩
  refine ⟨k, by rw [hτ, hk], ?_⟩
  -- plain time `N = τ_r`
  set N : ℕ := eta ω r with hN
  have hj := jdict_eta_Zhat hL hR r
  rw [hk] at hj
  have hjd : jdict ω (k + 1) = ph ω k + 1 := by simp [jdict]
  have hle : ph ω k + 1 ≤ N := by rw [← hjd, hj]
  have hM := nS_ge_of_ph hL hR hle
  obtain ⟨ι, ν, hd, -⟩ := canonQ_all hL hR N
  have hη : eta ω (j - 1) ≤ N := eta_mono hR (by omega)
  have hLRp : j - 1 < (stageN ω N).LR.length := (lt_LRn_iff_eta_le hR (j - 1) N).2 hη
  have hgp := KState.good_stageN ω N
  have hwfp := hgp.inv.wf
  set ep := (stageN ω N).LR[j - 1] with hep
  have hepmem : ep ∈ (stageN ω N).LR := List.getElem_mem hLRp
  have hepl : ep < (stageN ω N).E.length := hwfp.lr_lt ep hepmem
  have hhead : ((stageN ω N).edge ep).head = hpNat (u (j : ℤ)) := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hj' : j' + 1 - 1 = j' := by omega
    have h1 := (LR_entry_eta hR (j' + 1)).2.1
    have h2 : eastVtx ω (j' + 1) = some ((stageN ω N).edge ep).head := by
      simp only [eastVtx]
      rw [lrEntry_eq ω (show j' < (stageN ω N).LR.length from hLRp), Option.bind_some]
      exact edgeEnd_head_eq ω hepl
    rw [h2] at h1
    have h3 := xk_pos hR (k := j' + 1) (by omega)
    rw [← h1] at h3
    have h4 := hu' ((j' + 1 : ℕ) : ℤ)
    rw [h3] at h4
    exact Option.some.inj h4
  set ζ' := Zhat ω with hζ'
  rw [← hω] at hM
  have hkM : k ≤ nS ω N := by omega
  have hηz : eta ζ' (j - 1) ≤ k := by
    have := eta_lt_of_lt hRz (show j - 1 < r by omega)
    omega
  have hLk : j - 1 < (stageN ζ' k).LR.length := (lt_LRn_iff_eta_le hRz (j - 1) k).2 hηz
  have hLM : j - 1 < (stageN ζ' (nS ω N)).LR.length :=
    (lt_LRn_iff_eta_le hRz (j - 1) _).2 (by omega)
  set ê := (stageN ζ' k).LR[j - 1] with hê
  have hêmem : ê ∈ (stageN ζ' k).LR := List.getElem_mem hLk
  have hgk := KState.good_stageN ζ' k
  have hgM := KState.good_stageN ζ' (nS ω N)
  have hêl : ê < (stageN ζ' k).E.length := hgk.inv.wf.lr_lt ê hêmem
  have hêM : (stageN ζ' (nS ω N)).LR[j - 1] = ê := by
    have h1 := lrEntry_eq ζ' hLk
    have h2 := lrEntry_eq ζ' hLM
    rw [h1] at h2
    exact (Option.some.inj h2).symm
  have hlr : ep = ι ê := by
    have h1 : (stageN ω N).LR = (stageN ζ' (nS ω N)).LR.map ι := hd.LR
    have h2 : (stageN ω N).LR[j - 1] = ι ((stageN ζ' (nS ω N)).LR[j - 1]) := by
      simp only [h1, List.getElem_map]
    rw [hep, h2, hêM]
  have hêM' : ê < (stageN ζ' (nS ω N)).E.length := by
    have := hgM.inv.wf.lr_lt _ (List.getElem_mem hLM)
    rwa [hêM] at this
  have hold := stageN_edge_old ζ' hkM hêl
  have herec := hd.erec ê hêM'
  have hν : ν ((stageN ζ' k).edge ê).head = hpNat (u (j : ℤ)) := by
    have := hhead
    rw [hlr, herec] at this
    rw [← hold.2.2.1]
    exact this
  have hx0 : hpNat (u 0) = 0 := by
    have h1 := hu' 0
    rw [xk_zero, endId_zero_false] at h1
    exact (Option.some.inj h1).symm
  have hν0 : ν 0 = 0 := by
    have h2 := hd.erec 0 (lt_of_le_of_lt (Nat.zero_le _) hêM')
    rw [hd.root] at h2
    have h3 := congrArg (fun e => e.tail) h2
    simp only [root_tail_eq_zero] at h3
    exact h3.symm
  have hnv : 0 < (stageN ζ' k).nv := by
    have := hgk.inv.nv2
    omega
  have hy : IsLRHeadVtx (stageN ζ' k) ((stageN ζ' k).edge ê).head := ⟨ê, hêmem, rfl⟩
  let x0 : StageVtx (stageN ζ' k) := ⟨0, hnv⟩
  let y0 : StageVtx (stageN ζ' k) := ⟨_, IsLRHeadVtx.lt_nv hgk hy⟩
  have hx0' : x0.1 = ((stageN ζ' k).edge 0).tail := by
    show 0 = _
    rw [root_tail_eq_zero]
  refine ⟨x0, y0, by rw [endId_zero_false], hy, ?_⟩
  obtain ⟨hreach, k', hk'⟩ := lr_head_reachable_root ζ' k x0 y0 hx0' hy
  obtain ⟨P, hP⟩ := DirectedDistances.exists_length_eq_sdp hreach
  have hkk : (((DirectedDistances.sdp x0 y0 : ℕ∞)) : WithBot ℕ∞) = (((k' : ℕ) : ℕ∞) : WithBot ℕ∞) := hk'
  have hkk' := WithBot.coe_inj.1 hkk
  have hPk : P.length = k' := by exact_mod_cast hP.trans hkk'
  let G := ((stageEmb ζ' hkM).comp (dictPrefunctor hd)).comp (halfEmb ω N)
  have hb := sdp_busemann_le_length u (fun k => X ξ k.1) hU _ hw j
    (a := G.obj x0) (b := G.obj y0)
    (show (ν 0 : ℕ) = hpNat (u 0) by rw [hν0, hx0])
    (show (ν ((stageN ζ' k).edge ê).head : ℕ) = hpNat (u (j : ℤ)) from hν) (G.mapPath P)
  rw [mapPath_length G P, hPk] at hb
  have hak : a ≤ (k' : ℝ) := by
    have : -((X ξ (j : ℤ) : ℤ) : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hb
    linarith
  rw [hk']
  have : ⌈a⌉₊ ≤ k' := Nat.ceil_le.2 hak
  exact_mod_cast this

/-- Root pair for small `r`: on good sequences, `τ̂_r^R` is finite and the root edge gives `SDP ≥ 1`. -/
theorem hat_root_pair {ω : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ω n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ω n ≤ c) {r : ℕ} (hr : 1 ≤ r) :
    ∃ k : ℕ, hatTauR r (Zhat ω) = ((k + 1 : ℕ) : ℕ∞) ∧
      ∃ x y : StageVtx (stageN (Zhat ω) k), x.1 = endId (Zhat ω) 0 false ∧
        IsLRHeadVtx (stageN (Zhat ω) k) y.1 ∧
        (((1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.dist XDPKind.sdp x y := by
  have hRz := hR_Zhat hL hR
  have hτ := hatTauR_eq_eta hRz r hr
  have h3 := eta_eq hRz r
  have hpos : 1 ≤ eta (Zhat ω) r := by
    by_contra hc
    have h0 : eta (Zhat ω) r = 0 := by omega
    rw [h0] at h3
    simp [Rw2, ZwalkN] at h3
    omega
  obtain ⟨k, hk⟩ : ∃ k, eta (Zhat ω) r = k + 1 := ⟨eta (Zhat ω) r - 1, by omega⟩
  refine ⟨k, by rw [hτ, hk], ?_⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_root_sdp_pair (Zhat ω) k
  exact ⟨x, y, by rw [endId_zero_false]; rw [hx, root_tail_eq_zero], hy, hxy⟩

/-- **Lemma 7.7 (SDP lower bound for the hat cell).** -/
theorem lemma_7_7 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 < A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - ε ≤ μ.real {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        ∃ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false ∧
          IsLRHeadVtx (stageN ζ k) y.1 ∧
          (((⌈A⁻¹ * (r : ℝ) ^ (2 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.sdp.dist x y} := by
  obtain ⟨X, hXm, hXB⟩ := (BipolarUniversality.prop_1_5 W XDPKind.sdp).2
  obtain ⟨a, ha, k₀, hreg⟩ := sdpRegular W X hXm hXB ε hε
  set d : ℝ := dS (gammaOf W) with hd
  have hd0 : 0 < d := by
    obtain ⟨h1, -⟩ := BipolarUniversality.Thm16.alpha_S_mem W
    linarith
  set A : ℝ := max 2 (max a⁻¹ ((k₀ : ℝ) ^ (2 / d))) with hA
  have hA2 : 2 ≤ A := le_max_left _ _
  have hA0 : 0 < A := by linarith
  refine ⟨A, by linarith, fun r hr => ?_⟩
  set C : Set (ℤ → Step) := {ξ | OscZ ξ ∧ BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0)
    (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => X ξ k.1) ∧
    (∀ u : ℤ → HalfPlane (shiftSeq ξ 0),
      (∀ k : ℤ, xk (shiftSeq ξ 0) k = some (hpNat (u k))) →
      Admissible Set.univ u (seqOf (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0)))) ∧
    ZlGoodSeq (shiftSeq ξ 0)} with hC
  have hCae : ∀ᵐ ξ ∂W.lawZ, ξ ∈ C := by
    filter_upwards [ae_oscZ W, hXB, ae_east_admissible W, lawZ_ae_goodSeq W] with ξ h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  by_cases hk : k₀ ≤ r
  · set b : ℝ := a * (r : ℝ) ^ (2 / d) with hb
    have hRm := measurableSet_regEvent X hXm r b
    have hG := real_inter_ge W.lawZ hRm MeasurableSet.univ hCae (b := 0) (a := ε) (hreg r hk)
      (by simp [probReal_univ])
    refine le_trans (by linarith) (hat_lawZ_le W μ hμ _ _ ?_)
    · rintro ξ ⟨⟨⟨j, hjr, hj⟩, -⟩, hO, hBξ, hadm, -⟩
      have hX0 : X ξ 0 = 0 := by
        obtain ⟨u, _, h0, _⟩ := hBξ
        exact h0
      have hj1 : 1 ≤ j := by
        by_contra hc
        have : j = 0 := by omega
        subst this
        simp only [Nat.cast_zero] at hj
        rw [hX0] at hj
        simp only [Int.cast_zero] at hj
        have : 0 < b := by positivity
        linarith
      have hab : A⁻¹ * (r : ℝ) ^ (2 / d) ≤ b := by
        rw [hb]
        have h1 : A⁻¹ ≤ a := by
          rw [inv_le_comm₀ hA0 ha]
          exact le_trans (le_max_left _ _) (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      exact hat_sdp_pair X hO hBξ hadm hr hj1 hjr (a := A⁻¹ * (r : ℝ) ^ (2 / d)) (by linarith)
  · push Not at hk
    have hG := real_inter_ge W.lawZ (MeasurableSet.univ : MeasurableSet (Set.univ : Set (ℤ → Step)))
      MeasurableSet.univ hCae (a := 0) (b := 0) (by simp [probReal_univ]) (by simp [probReal_univ])
    refine le_trans (by linarith) (hat_lawZ_le W μ hμ _ _ ?_)
    · rintro ξ ⟨⟨-, -⟩, -, -, -, hgood⟩
      obtain ⟨hL, hR⟩ := hgood
      obtain ⟨k, hkk, x, y, hx, hy, hxy⟩ := hat_root_pair hL hR hr
      refine ⟨k, hkk, x, y, hx, hy, le_trans ?_ hxy⟩
      have hceil : ⌈A⁻¹ * (r : ℝ) ^ (2 / d)⌉₊ ≤ 1 := by
        refine Nat.ceil_le.2 ?_
        rw [Nat.cast_one, inv_mul_le_iff₀ hA0]
        have h1 : (r : ℝ) ^ (2 / d) ≤ (k₀ : ℝ) ^ (2 / d) := by
          have : (r : ℝ) ≤ k₀ := by exact_mod_cast hk.le
          exact Real.rpow_le_rpow (by positivity) this (by positivity)
        have h2 : (k₀ : ℝ) ^ (2 / d) ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
        linarith
      exact_mod_cast hceil

end BipolarUniversality.Section7

end
