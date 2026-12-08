module

public import Mathlib
public import BipolarUniversality.Internal.Sec6.Vb118
public import BipolarUniversality.Internal.Sec6.Lemma612
public import BipolarUniversality.Internal.Sec5.TailLevels
public import BipolarUniversality.Internal.Sec5.TailUniform
import BipolarUniversality.Frozen.Anchors.prop_4_2_i
import BipolarUniversality.Frozen.Anchors.prop_4_2_ii
import BipolarUniversality.Frozen.Anchors.prop_4_2_iii
import BipolarUniversality.Frozen.Anchors.prop_1_7_i
import BipolarUniversality.Frozen.Anchors.prop_1_7_ii
import BipolarUniversality.Frozen.Anchors.prop_1_7_iii
import BipolarUniversality.Internal.Sec5.Thm19vaLevels

/-!
# Theorem 1.9 (vb), levels: tails of the centered walks

`paper.txt:L4232-L4300`.  Abstract statement `levels_centered`: if `S` is a process with `S 0 = 0` a.s. whose
increments are i.i.d., centered, `≥ -1` a.s. and whose upper tail is `c k^{-α}`, `α ∈ (1, 2)`, then
`S b` has upper tail constant `b c` (non-negative shift `Σ (D_r + 1)`, `Sec5.TailLim.sum`), and
`P(S b > k)`, `P(S b < -k)` are both `≤ C b k^{-α}` (Lemma 6.12).
-/

@[expose] public section

namespace BipolarUniversality.Sec6

open MeasureTheory ProbabilityTheory Filter Asymptotics BipolarBusemann
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem levels_centered {S : ℕ → Ω → ℝ} {α c : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hS0 : S 0 =ᵐ[μ] 0) (hmeas : ∀ r, Measurable (S r))
    (hlow : ∀ r, ∀ᵐ ω ∂μ, -1 ≤ S (r + 1) ω - S r ω)
    (hind : iIndepFun (fun r ω => S (r + 1) ω - S r ω) μ)
    (hid : ∀ r, IdentDistrib (fun ω => S (r + 1) ω - S r ω) (fun ω => S 1 ω - S 0 ω) μ μ)
    (hint : Integrable (fun ω => S 1 ω - S 0 ω) μ) (hmean : ∫ ω, (S 1 ω - S 0 ω) ∂μ = 0)
    (hc : Sec5.TailLim μ (fun ω => S 1 ω - S 0 ω) α c) :
    (∀ b : ℕ, Sec5.TailLim μ (S b) α (b * c)) ∧ (∀ b : ℕ, 0 ≤ᵐ[μ] fun ω => S b ω + b) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ (b : ℕ) (k : ℝ), 1 ≤ k →
        μ.real {ω | k < S b ω} ≤ C * b * k ^ (-α) ∧ μ.real {ω | S b ω < -k} ≤ C * b * k ^ (-α)) ∧
      (∀ b : ℕ, Integrable (S b) μ ∧ ∫ ω, S b ω ∂μ = 0 ∧
        ∫ ω, ‖S b ω‖ ∂μ ≤ b * ∫ ω, ‖S 1 ω - S 0 ω‖ ∂μ) := by
  have hα0 : 0 < α := by linarith
  set D : ℕ → Ω → ℝ := fun r ω => S (r + 1) ω - S r ω with hD
  have hDmeas : ∀ r, Measurable (D r) := fun r => (hmeas (r + 1)).sub (hmeas r)
  have hsum : ∀ b : ℕ, S b =ᵐ[μ] ∑ r ∈ Finset.range b, D r := by
    intro b
    induction b with
    | zero => simpa using hS0
    | succ b ih =>
      filter_upwards [ih] with ω hω
      rw [Finset.sum_range_succ, Pi.add_apply, ← hω]
      simp only [hD]
      ring
  have hall := ae_all_iff.2 hlow
  have hDtail : ∀ r, Sec5.TailLim μ (D r) α c := by
    intro r
    have : ∀ k : ℝ, μ.real {ω | k < D r ω} = μ.real {ω | k < S 1 ω - S 0 ω} := by
      intro k
      exact congrArg ENNReal.toReal ((hid r).measure_mem_eq (measurableSet_Ioi (a := k)))
    unfold Sec5.TailLim at hc ⊢
    simpa only [this] using hc
  -- the shifted increments
  set Wd : ℕ → Ω → ℝ := fun r ω => D r ω + 1 with hW
  have hWmeas : ∀ r, Measurable (Wd r) := fun r => (hDmeas r).add_const 1
  have hWnn : ∀ r, 0 ≤ᵐ[μ] Wd r := fun r => by
    filter_upwards [hlow r] with ω h
    simp only [hW, hD, Pi.zero_apply]; linarith
  have hWind : iIndepFun Wd μ :=
    hind.comp (fun _ x => x + 1) (fun _ => measurable_id.add_const 1)
  have hWtail : ∀ r, Sec5.TailLim μ (Wd r) α c := by
    intro r
    have h := tendsto_rpow_mul_shift (hDtail r) (-1)
    unfold Sec5.TailLim
    refine h.congr fun k => ?_
    congr 1
    refine congrArg _ ?_
    ext ω
    simp only [hW, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hWs := Sec5.TailLim.sum (μ := μ) hα0 hWmeas hWnn hWind hWtail
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b
    have h1 : Sec5.TailLim μ (fun ω => S b ω + b) α (b * c) := by
      refine (hWs b).congr_ae ?_
      filter_upwards [hsum b] with ω hω
      simp only [Finset.sum_apply, hW, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, hω]
    have h2 := tendsto_rpow_mul_shift h1 (b : ℝ)
    unfold Sec5.TailLim
    refine h2.congr fun k => ?_
    congr 1
    refine congrArg _ ?_
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  · intro b
    filter_upwards [hsum b, hall] with ω h1 h2
    rw [h1]
    simp only [Finset.sum_apply, Pi.zero_apply]
    have : ∑ r ∈ Finset.range b, (-1 : ℝ) ≤ ∑ r ∈ Finset.range b, D r ω :=
      Finset.sum_le_sum fun r _ => h2 r
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  · obtain ⟨K, hK, hKt⟩ := (hDtail 0).exists_bound hα0
    obtain ⟨C, hC0, hC⟩ := lemma_6_12 (P := μ) (Z := D) hDmeas hind hid hα1 hα2 hK hint hmean
      (hlow 0) hKt
    refine ⟨C, hC0, fun b k hk => ⟨?_, ?_⟩⟩
    · have := (hC b k hk).1
      refine le_of_eq_of_le (measureReal_congr ?_) this
      filter_upwards [hsum b] with ω hω
      simp only [Finset.sum_apply] at hω
      simp only [hω]
    · have := (hC b k hk).2
      refine le_of_eq_of_le (measureReal_congr ?_) this
      filter_upwards [hsum b] with ω hω
      simp only [Finset.sum_apply] at hω
      simp only [hω]
  · have hDint : ∀ r, Integrable (D r) μ := fun r => (hid r).integrable_iff.2 hint
    have hDn : ∀ r, ∫ ω, ‖D r ω‖ ∂μ = ∫ ω, ‖S 1 ω - S 0 ω‖ ∂μ := fun r =>
      ((hid r).comp measurable_norm).integral_eq
    intro b
    have hSint : Integrable (S b) μ :=
      (integrable_finsetSum _ fun r _ => hDint r).congr (by
        filter_upwards [hsum b] with ω h
        simpa only [Finset.sum_apply] using h.symm)
    have hsum' : S b =ᵐ[μ] fun ω => ∑ r ∈ Finset.range b, D r ω := by
      filter_upwards [hsum b] with ω h
      simpa only [Finset.sum_apply] using h
    refine ⟨hSint, ?_, ?_⟩
    · rw [integral_congr_ae hsum', integral_finsetSum _ fun r _ => hDint r]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [(hid r).integral_eq]; exact hmean
    · have h1 : ∫ ω, ‖S b ω‖ ∂μ ≤ ∫ ω, ∑ r ∈ Finset.range b, ‖D r ω‖ ∂μ := by
        refine integral_mono_ae hSint.norm (integrable_finsetSum _ fun r _ => (hDint r).norm) ?_
        filter_upwards [hsum'] with ω hω
        rw [hω]
        exact norm_sum_le _ _
      refine h1.trans_eq ?_
      rw [integral_finsetSum _ fun r _ => (hDint r).norm]
      simp only [hDn, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

section Levels

variable (W : Weights)

theorem levels_X_sdp (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    {α c : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hint : Integrable (fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) W.lawZ)
    (hmean : ∫ ξ, ((X ξ 1 - X ξ 0 : ℤ) : ℝ) ∂W.lawZ = 0)
    (hc : Sec5.TailLim W.lawZ (fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) α c) :
    (∀ b : ℕ, Sec5.TailLim W.lawZ (fun ξ => ((X ξ (b : ℤ) : ℤ) : ℝ)) α (b * c)) ∧
      (∀ b : ℕ, 0 ≤ᵐ[W.lawZ] fun ξ => ((X ξ (b : ℤ) : ℤ) : ℝ) + b) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ (b : ℕ) (k : ℝ), 1 ≤ k →
        W.lawZ.real {ξ | k < ((X ξ (b : ℤ) : ℤ) : ℝ)} ≤ C * b * k ^ (-α) ∧
        W.lawZ.real {ξ | ((X ξ (b : ℤ) : ℤ) : ℝ) < -k} ≤ C * b * k ^ (-α)) ∧
      (∀ b : ℕ, Integrable (fun ξ => ((X ξ (b : ℤ) : ℤ) : ℝ)) W.lawZ ∧
        ∫ ξ, ((X ξ (b : ℤ) : ℤ) : ℝ) ∂W.lawZ = 0 ∧
        ∫ ξ, ‖((X ξ (b : ℤ) : ℤ) : ℝ)‖ ∂W.lawZ ≤
          b * ∫ ξ, ‖((X ξ 1 : ℤ) : ℝ) - ((X ξ 0 : ℤ) : ℝ)‖ ∂W.lawZ) := by
  have : IsProbabilityMeasure W.lawZ := inferInstance
  set S : ℕ → (ℤ → Step) → ℝ := fun b ξ => ((X ξ (b : ℤ) : ℤ) : ℝ) with hS
  have hmX : ∀ b : ℤ, Measurable fun ξ => X ξ b := fun b => (measurable_pi_apply b).comp hX
  have hphi : Measurable (fun z : ℤ => ((z : ℤ) : ℝ)) := measurable_of_countable _
  have hmeas : ∀ r, Measurable (S r) := fun r => hphi.comp (hmX (r : ℤ))
  have e1 : ∀ r : ℕ, (fun ξ => S (r + 1) ξ - S r ξ) = (fun z : ℤ => ((z : ℤ) : ℝ)) ∘
        (fun ξ => X ξ ((r : ℤ) + 1) - X ξ (((r : ℤ) + 1) - 1)) := by
    intro r; funext ξ
    simp only [hS, Function.comp_apply]
    push_cast; ring_nf
  have e2 : (fun ξ => S 1 ξ - S 0 ξ) = (fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) := by
    funext ξ; simp only [hS]; push_cast; ring
  have hind : iIndepFun (fun r ξ => S (r + 1) ξ - S r ξ) W.lawZ := by
    have h1 := (prop_1_7_i W XDPKind.sdp X hX hBX).precomp
      (g := fun r : ℕ => ((r : ℤ) + 1)) (fun a b h => by simpa using h)
    have h2 := h1.comp (fun _ => fun z : ℤ => ((z : ℤ) : ℝ)) (fun _ => hphi)
    have hfun : (fun r ξ => S (r + 1) ξ - S r ξ) = fun (r : ℕ) ξ =>
        (fun z : ℤ => ((z : ℤ) : ℝ)) (X ξ ((r : ℤ) + 1) - X ξ (((r : ℤ) + 1) - 1)) := by
      funext r ξ
      simp only [hS]
      push_cast; ring_nf
    rw [hfun]
    exact h2
  have hid : ∀ r, IdentDistrib (fun ξ => S (r + 1) ξ - S r ξ) (fun ξ => S 1 ξ - S 0 ξ)
      W.lawZ W.lawZ := by
    intro r
    have h := ((prop_1_7_ii W XDPKind.sdp X hX hBX).1 ((r : ℤ) + 1) (by omega)).comp hphi
    rw [e1 r, e2]
    have e3 : (fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) = (fun z : ℤ => ((z : ℤ) : ℝ)) ∘
        (fun ξ => X ξ 1 - X ξ 0) := rfl
    rw [e3]; exact h
  have hlow : ∀ r, ∀ᵐ ξ ∂W.lawZ, -1 ≤ S (r + 1) ξ - S r ξ := by
    intro r
    filter_upwards [prop_1_7_iii W XDPKind.sdp X hX hBX] with ξ h
    have h1 := (h ((r : ℤ) + 1) (by omega)).2 rfl
    have h1' : -1 ≤ X ξ ((r : ℤ) + 1) - X ξ (r : ℤ) := by simpa using h1
    have h2 : (-1 : ℝ) ≤ ((X ξ ((r : ℤ) + 1) - X ξ (r : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1'
    simp only [hS]
    push_cast at h2 ⊢
    linarith
  have hS0 : S 0 =ᵐ[W.lawZ] 0 := by
    filter_upwards [Sec5.ae_X_zero W XDPKind.sdp X hBX] with ξ h
    simp [hS, h]
  exact levels_centered hα1 hα2 hS0 hmeas hlow hind hid (by rw [e2]; exact hint)
    (by rw [e2]; exact hmean) (by rw [e2]; exact hc)

theorem levels_Y_sdp (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    {α c : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hint : Integrable (fun ξ => ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ)) W.lawZ)
    (hmean : ∫ ξ, ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ) ∂W.lawZ = 0)
    (hc : Sec5.TailLim W.lawZ (fun ξ => ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ)) α c) :
    (∀ a : ℕ, Sec5.TailLim W.lawZ (fun ξ => ((Y ξ a : ℤ) : ℝ)) α (a * c)) ∧
      (∀ a : ℕ, 0 ≤ᵐ[W.lawZ] fun ξ => ((Y ξ a : ℤ) : ℝ) + a) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ) (k : ℝ), 1 ≤ k →
        W.lawZ.real {ξ | k < ((Y ξ a : ℤ) : ℝ)} ≤ C * a * k ^ (-α) ∧
        W.lawZ.real {ξ | ((Y ξ a : ℤ) : ℝ) < -k} ≤ C * a * k ^ (-α)) ∧
      (∀ a : ℕ, Integrable (fun ξ => ((Y ξ a : ℤ) : ℝ)) W.lawZ ∧
        ∫ ξ, ((Y ξ a : ℤ) : ℝ) ∂W.lawZ = 0 ∧
        ∫ ξ, ‖((Y ξ a : ℤ) : ℝ)‖ ∂W.lawZ ≤
          a * ∫ ξ, ‖((Y ξ 1 : ℤ) : ℝ) - ((Y ξ 0 : ℤ) : ℝ)‖ ∂W.lawZ) := by
  have : IsProbabilityMeasure W.lawZ := inferInstance
  set S : ℕ → (ℤ → Step) → ℝ := fun a ξ => ((Y ξ a : ℤ) : ℝ) with hS
  have hmY : ∀ a : ℕ, Measurable fun ξ => Y ξ a := fun a => (measurable_pi_apply a).comp hY
  have hphi : Measurable (fun z : ℤ => ((z : ℤ) : ℝ)) := measurable_of_countable _
  have hmeas : ∀ r, Measurable (S r) := fun r => hphi.comp (hmY r)
  have e1 : ∀ r : ℕ, (fun ξ => S (r + 1) ξ - S r ξ) = (fun z : ℤ => ((z : ℤ) : ℝ)) ∘
        (fun ξ => Y ξ ((Nat.succPNat r : ℕ+) : ℕ) - Y ξ (((Nat.succPNat r : ℕ+) : ℕ) - 1)) := by
    intro r; funext ξ
    simp only [hS, Nat.succPNat_coe, Function.comp_apply]
    push_cast; ring
  have e2 : (fun ξ => S 1 ξ - S 0 ξ) = (fun ξ => ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ)) := by
    funext ξ; simp only [hS]; push_cast; ring
  have hind : iIndepFun (fun r ξ => S (r + 1) ξ - S r ξ) W.lawZ := by
    have h1 := (prop_4_2_i W XDPKind.sdp Y hY hBY).precomp
      (g := fun r : ℕ => Nat.succPNat r) (fun a b h => Nat.succPNat_inj.1 h)
    have h2 := h1.comp (fun _ => fun z : ℤ => ((z : ℤ) : ℝ)) (fun _ => hphi)
    have hfun : (fun r ξ => S (r + 1) ξ - S r ξ) = fun r ξ =>
        (fun z : ℤ => ((z : ℤ) : ℝ))
          (Y ξ ((Nat.succPNat r : ℕ+) : ℕ) - Y ξ (((Nat.succPNat r : ℕ+) : ℕ) - 1)) := by
      funext r ξ
      simp only [hS, Nat.succPNat_coe]
      push_cast; ring
    rw [hfun]
    exact h2
  have hid : ∀ r, IdentDistrib (fun ξ => S (r + 1) ξ - S r ξ) (fun ξ => S 1 ξ - S 0 ξ)
      W.lawZ W.lawZ := by
    intro r
    have h := (prop_4_2_ii W XDPKind.sdp Y hY hBY (Nat.succPNat r)).comp hphi
    rw [e1 r, e2]
    have e3 : (fun ξ => ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ)) = (fun z : ℤ => ((z : ℤ) : ℝ)) ∘
        (fun ξ => Y ξ 1 - Y ξ 0) := rfl
    rw [e3]; exact h
  have hlow : ∀ r, ∀ᵐ ξ ∂W.lawZ, -1 ≤ S (r + 1) ξ - S r ξ := by
    intro r
    filter_upwards [prop_4_2_iii W XDPKind.sdp Y hY hBY] with ξ h
    have h1 := (h (Nat.succPNat r)).2 rfl
    simp only [Nat.succPNat_coe] at h1
    have h2 : (-1 : ℝ) ≤ ((Y ξ (r + 1) - Y ξ r : ℤ) : ℝ) := by exact_mod_cast (by simpa using h1)
    simp only [hS]
    push_cast at h2 ⊢
    linarith
  have hS0 : S 0 =ᵐ[W.lawZ] 0 := by
    filter_upwards [Sec5.ae_Y_zero W XDPKind.sdp Y hBY] with ξ h
    simp [hS, h]
  exact levels_centered hα1 hα2 hS0 hmeas hlow hind hid (by rw [e2]; exact hint)
    (by rw [e2]; exact hmean) (by rw [e2]; exact hc)

end Levels

end BipolarUniversality.Sec6
