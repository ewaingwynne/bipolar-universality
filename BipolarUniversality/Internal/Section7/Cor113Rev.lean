module

public import Mathlib
public import BipolarUniversality.Internal.Section7.ReversalStage
public import BipolarUniversality.Frozen.Defs.instQuiverStageVtx
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dS
public import BipolarUniversality.Frozen.Defs.IsLowerBdyVtx
public import BipolarUniversality.Frozen.Defs.IsUpperBdyVtx
public import BipolarUniversality.Frozen.Defs.HasOutEdge
public import BipolarUniversality.Frozen.Defs.HasInEdge
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaL
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaR
public import BipolarBusemann.Internal.Section4.ZhatLawMain
public import BipolarBusemann.Internal.Section4.QBusLim
public import BipolarBusemann.Internal.LocalLimit.MeasBall

/-!
# Corollary 1.13, bullet 2 from bullet 1 by reversal (packet S7-H prep, [BG25, Section 7])

For the dual weights `W.dual` the stage map of the reversed-and-swapped steps is the arrow-reversed copy of the
stage map (`Reversal.revIso_stage`); this exchanges the lower and upper boundaries and `HasOutEdge` with
`HasInEdge`, and reverses the arguments of the directed distances.  Hence bullet 2 of `cor_1_13` for `W`
is the same event as bullet 1 for the reversed walk, whose law is `W.dual.lawN`.

* `gammaOf_dual`: `gammaOf W.dual = gammaOf W` (the correlation `ρ`, hence `γ`, `d_L`, `d_S` are unchanged).
* `Bullet1State`, `Bullet2State`: the first two conjuncts of `cor_1_13` as properties of a `KState`, with the
  bound `K` (the number `⌊C n^{1/d_S}⌋₊`) abstracted.
* `bullet2State_iff_bullet1State_rev`: the deterministic exchange under a `RevIso`.
* `lawZ_bullet2_eq_dual_bullet1`: `P_W(bullet 2 at `n`) = P_{W.dual}(bullet 1 at `n`)`.
* `bullet2_of_bullet1_dual`: the conditional helper: bullet 1 of `cor_1_13` for `W.dual` (some `C`, all `n`)
  implies bullet 2 for `W` with the same `C` and the same probability bound.
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory ProbabilityTheory BipolarUniversality.Section7.Reversal

/-! ### The weights `W.dual` have the same `γ` -/

theorem step_vec_swap (t : Step) :
    (Step.swap t).vec = (-t.vec.2, -t.vec.1) := by
  cases t <;> simp [Step.swap, Step.vec]

theorem sigmaL_dual (W : Weights) : W.dual.sigmaL = W.sigmaR := by
  unfold Weights.sigmaL Weights.sigmaR
  rw [Weights.nu_dual]
  unfold nuDual
  rw [variance_map (measurable_from_top.aemeasurable) (measurable_from_top.aemeasurable)]
  congr 1
  have : ((fun s : Step => ((s.vec.1 : ℤ) : ℝ)) ∘ Step.swap) =
      fun s : Step => -((s.vec.2 : ℤ) : ℝ) := by
    funext s
    simp [step_vec_swap]
  rw [this]
  exact variance_fun_neg

theorem sigmaR_dual (W : Weights) : W.dual.sigmaR = W.sigmaL := by
  unfold Weights.sigmaL Weights.sigmaR
  rw [Weights.nu_dual]
  unfold nuDual
  rw [variance_map (measurable_from_top.aemeasurable) (measurable_from_top.aemeasurable)]
  congr 1
  have : ((fun s : Step => ((s.vec.2 : ℤ) : ℝ)) ∘ Step.swap) =
      fun s : Step => -((s.vec.1 : ℤ) : ℝ) := by
    funext s
    simp [step_vec_swap]
  rw [this]
  exact variance_fun_neg

theorem rho_dual (W : Weights) : W.dual.rho = W.rho := by
  unfold Weights.rho
  rw [sigmaL_dual, sigmaR_dual, Weights.nu_dual]
  unfold nuDual
  rw [covariance_map (measurable_from_top.aestronglyMeasurable)
    (measurable_from_top.aestronglyMeasurable) (measurable_from_top.aemeasurable)]
  have h1 : ((fun s : Step => ((s.vec.1 : ℤ) : ℝ)) ∘ Step.swap) =
      fun s : Step => -((s.vec.2 : ℤ) : ℝ) := by
    funext s
    simp [step_vec_swap]
  have h2 : ((fun s : Step => ((s.vec.2 : ℤ) : ℝ)) ∘ Step.swap) =
      fun s : Step => -((s.vec.1 : ℤ) : ℝ) := by
    funext s
    simp [step_vec_swap]
  rw [h1, h2, covariance_fun_neg_left, covariance_fun_neg_right, neg_neg, covariance_comm,
    mul_comm W.sigmaR W.sigmaL]

/-- The dual weights have the same `γ` (hence the same `d_L`, `d_S`). -/
theorem gammaOf_dual (W : Weights) : gammaOf W.dual = gammaOf W := by
  unfold gammaOf
  rw [rho_dual]

/-! ### Bullets 1 and 2 as properties of a state -/

/-- Bullet 1 of `cor_1_13` for a state `s` with distance bound `K`. -/
def Bullet1State (s : KState) (K : ℕ) : Prop :=
  ∀ x : StageVtx s, IsLowerBdyVtx s x.1 → HasOutEdge s x.1 →
    ∃ y : StageVtx s, IsUpperBdyVtx s y.1 ∧
      XDPKind.sdp.dist x y ≤ (((K : ℕ) : ℕ∞) : WithBot ℕ∞)

/-- Bullet 2 of `cor_1_13` for a state `s` with distance bound `K`. -/
def Bullet2State (s : KState) (K : ℕ) : Prop :=
  ∀ y : StageVtx s, IsUpperBdyVtx s y.1 → HasInEdge s y.1 →
    ∃ x : StageVtx s, IsLowerBdyVtx s x.1 ∧
      XDPKind.sdp.dist x y ≤ (((K : ℕ) : ℕ∞) : WithBot ℕ∞)

theorem bullet2State_of_bullet1State {s s' : KState} (R : RevIso s s') {K : ℕ}
    (h : Bullet1State s' K) : Bullet2State s K := by
  intro y hy hyin
  have hl : IsLowerBdyVtx s' (R.e y).1 := (R.upper y).1 hy
  have ho : HasOutEdge s' (R.e y).1 := (R.hasIn y).1 hyin
  obtain ⟨y', hy', hd⟩ := h (R.e y) hl ho
  obtain ⟨x, hx⟩ := R.e.surjective y'
  subst hx
  refine ⟨x, (R.lower x).2 hy', ?_⟩
  rw [← R.dist_eq XDPKind.sdp x y]
  exact hd

theorem bullet1State_of_bullet2State {s s' : KState} (R : RevIso s s') {K : ℕ}
    (h : Bullet2State s K) : Bullet1State s' K := by
  intro x' hx' hxo
  obtain ⟨y, hy⟩ := R.e.surjective x'
  subst hy
  have hu : IsUpperBdyVtx s y.1 := (R.upper y).2 hx'
  have hi : HasInEdge s y.1 := (R.hasIn y).2 hxo
  obtain ⟨x, hx, hd⟩ := h y hu hi
  refine ⟨R.e x, (R.lower x).1 hx, ?_⟩
  rw [R.dist_eq XDPKind.sdp x y]
  exact hd

/-! ### Transfer of probabilities -/

theorem real_preimage_of_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {F : α → β} (hF : Measurable F) (h : μ.map F = ν) {S : Set β}
    (hS : MeasurableSet S) : μ.real (F ⁻¹' S) = ν.real S := by
  rw [Measure.real, Measure.real, ← h, Measure.map_apply hF hS]

theorem measurableSet_stageN_prop (P : KState → Prop) (n : ℕ) :
    MeasurableSet {ζ : ℕ → Step | P (stageN ζ n)} :=
  Meas.measurableSet_stage_dep (fun s _ => P s) (fun s => MeasurableSet.const (P s)) n

theorem measurable_revSeq (n : ℕ) : Measurable (revSeq n) :=
  measurable_pi_iff.2 fun _ =>
    (measurable_from_top (f := Step.swap)).comp (measurable_pi_apply _)

/-- A property of the stage map `m_{0,n}` has the same `W.lawZ`-probability as the same property of
`stageN ζ n` under `W.lawN`. -/
theorem lawZ_real_stage_eq_lawN (W : Weights) (P : KState → Prop) (n : ℕ) :
    W.lawZ.real {ξ : ℤ → Step | P (stage ξ 0 n)} = W.lawN.real {ζ : ℕ → Step | P (stageN ζ n)} :=
  real_preimage_of_map (BipolarBusemann.Internal.Section4.measurable_shiftSeq 0)
    (BipolarBusemann.Internal.Section4.zl_map_shift0 W) (measurableSet_stageN_prop P n)

/-- The probability of bullet 2 at size `n` for `W` equals that of bullet 1 for `W.dual`. -/
theorem lawZ_bullet2_eq_dual_bullet1 (W : Weights) (n K : ℕ) :
    W.lawZ.real {ξ : ℤ → Step | Bullet2State (stage ξ 0 n) K} =
      W.dual.lawZ.real {ξ : ℤ → Step | Bullet1State (stage ξ 0 n) K} := by
  rw [lawZ_real_stage_eq_lawN W (fun s => Bullet2State s K) n,
    lawZ_real_stage_eq_lawN W.dual (fun s => Bullet1State s K) n]
  have hset : {ζ : ℕ → Step | Bullet2State (stageN ζ n) K} =
      revSeq n ⁻¹' {ζ : ℕ → Step | Bullet1State (stageN ζ n) K} := by
    ext ζ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    obtain ⟨R⟩ := revIso_stageN ζ n
    exact ⟨bullet1State_of_bullet2State R, bullet2State_of_bullet1State R⟩
  rw [hset]
  exact real_preimage_of_map (measurable_revSeq n) (lawN_rev_stage W n)
    (measurableSet_stageN_prop (fun s => Bullet1State s K) n)

/-- **Bullet 2 of `cor_1_13` from bullet 1 for the dual weights** (conditional helper).  If bullet 1 of the
frozen `cor_1_13` holds for `W.dual` with the probability bound `1 - δ'` for all `n ≥ 1` (constant `C`),
then bullet 2 holds for `W` with the same `C` and the same bound. -/
theorem bullet2_of_bullet1_dual (W : Weights) (δ' : ℝ)
    (h1 : ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n →
      1 - δ' ≤ W.dual.lawZ.real {ξ : ℤ → Step |
        ∀ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 →
          HasOutEdge (stage ξ 0 n) x.1 →
          ∃ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 ∧
            XDPKind.sdp.dist x y ≤
              (((⌊C * (n : ℝ) ^ (1 / dS (gammaOf W.dual))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)}) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n →
      1 - δ' ≤ W.lawZ.real {ξ : ℤ → Step |
        ∀ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 →
          HasInEdge (stage ξ 0 n) y.1 →
          ∃ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 ∧
            XDPKind.sdp.dist x y ≤
              (((⌊C * (n : ℝ) ^ (1 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)} := by
  obtain ⟨C, hC, h⟩ := h1
  refine ⟨C, hC, fun n hn => ?_⟩
  have hK : ⌊C * (n : ℝ) ^ (1 / dS (gammaOf W.dual))⌋₊ = ⌊C * (n : ℝ) ^ (1 / dS (gammaOf W))⌋₊ := by
    rw [gammaOf_dual]
  have hn' := h n hn
  rw [hK] at hn'
  have heq := lawZ_bullet2_eq_dual_bullet1 W n ⌊C * (n : ℝ) ^ (1 / dS (gammaOf W))⌋₊
  exact heq ▸ hn'

end BipolarUniversality.Section7
