/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.Sec5.Thm19vaLevels
public import BipolarUniversality.Internal.Sec5.Thm19vaMoments
import BipolarUniversality.Frozen.Anchors.prop_4_5
import BipolarUniversality.Frozen.Anchors.cor_4_8
import BipolarUniversality.Internal.FuncEq.LawA

/-!
# Theorem 1.9 (va), Steps 3-4: conditional tails and dominated summation

`paper.txt:L3463-3536`, PDF pp. 55-56.  The events `E^k_{ij}` (indexed by `EIdx`) are disjoint, measurable
and cover almost surely (Proposition 4.5 and `eWeight_tsum`), so for every measurable `B ⊆ ℤ`,
`P(X(0) - X(-1) ∈ B) = ∑ₜ P(E_t) P(-Y(a_t) + X'(b_t) ∈ B)` (`lawZ_real_decomp`, from Corollary 4.8).
The conditional tails of `S_a - T_b` (Step 3, `prod_diff_tail`, `prod_diff_tail_swap`) are
dominated by `C a k^{-ν}` (resp. `C b k^{-ν}`) by Step 4 (5.46), and
`tendsto_tsum_weighted_tail` is the dominated convergence step.
-/

@[expose] public section

open BipolarBusemann MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology ENNReal

namespace BipolarUniversality.Sec5

/-- Dominated convergence for the weighted sum of scaled conditional tails. -/
theorem tendsto_tsum_weighted_tail {ι : Type*} {ν Cb cc : ℝ} (w m : ι → ℝ) (f : ι → ℝ → ℝ)
    (hw0 : ∀ t, 0 ≤ w t) (hf0 : ∀ t k, 0 ≤ f t k)
    (hsum : Summable (fun t => w t * m t))
    (hlim : ∀ t, Tendsto (fun k : ℝ => k ^ ν * f t k) atTop (𝓝 (m t * cc)))
    (hbd : ∀ t (k : ℝ), 1 ≤ k → f t k ≤ Cb * m t * k ^ (-ν)) :
    Tendsto (fun k : ℝ => k ^ ν * ∑' t, w t * f t k) atTop (𝓝 (∑' t, w t * (m t * cc))) := by
  have hbound : Summable (fun t => w t * (Cb * m t)) := by
    have := hsum.mul_left Cb
    refine this.congr (fun t => ?_)
    ring
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (k : ℝ) (t : ι) => w t * (k ^ ν * f t k)) (g := fun t => w t * (m t * cc))
    (bound := fun t => w t * (Cb * m t)) hbound
    (fun t => (hlim t).const_mul (w t)) ?_
  · refine h.congr (fun k => ?_)
    rw [← tsum_mul_left]
    exact tsum_congr fun t => by ring
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk t
    have hk0 : 0 < k := by linarith
    have h1 := hbd t k hk
    have h2 : 0 ≤ k ^ ν * f t k := mul_nonneg (Real.rpow_nonneg hk0.le _) (hf0 t k)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 t) h2)]
    apply mul_le_mul_of_nonneg_left _ (hw0 t)
    calc k ^ ν * f t k ≤ k ^ ν * (Cb * m t * k ^ (-ν)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hk0.le _)
      _ = Cb * m t := by
          rw [show k ^ ν * (Cb * m t * k ^ (-ν)) = Cb * m t * (k ^ ν * k ^ (-ν)) by ring,
            ← Real.rpow_add hk0]
          simp



/-- The event `E^k_{ij}` attached to an index. -/
abbrev eEvent (t : EIdx) : Set (ℤ → Step) := EEvent t.k t.i t.j

theorem eEvent_inj {t t' : EIdx} {ξ : ℤ → Step} (h : ξ ∈ eEvent t) (h' : ξ ∈ eEvent t') : t = t' := by
  obtain ⟨n, hn, hk, hij⟩ := h
  obtain ⟨n', hn', hk', hij'⟩ := h'
  have hnn : n = n' := by
    rw [hn] at hn'; exact_mod_cast hn'
  subst hnn
  have h1 : (t.k : ℤ) = t'.k := by omega
  have h2 : (-(t.i : ℤ), (t.j : ℤ)) = (-(t'.i : ℤ), (t'.j : ℤ)) := by rw [← hij, ← hij']
  simp only [Prod.mk.injEq, neg_inj, Nat.cast_inj] at h2
  obtain ⟨hi, hj⟩ := h2
  obtain ⟨⟨i, j⟩, u⟩ := t
  obtain ⟨⟨i', j'⟩, u'⟩ := t'
  simp only [EIdx.i, EIdx.j, EIdx.k] at hi hj h1
  subst hi; subst hj
  have : (u : ℕ) = u' := by omega
  have hu : u = u' := Fin.ext this
  subst hu
  rfl

theorem measurableSet_eEvent (t : EIdx) : MeasurableSet (eEvent t) :=
  BipolarUniversality.FuncEq.measurableSet_EEvent t.k t.i t.j t.one_le_k t.k_le_i

theorem pairwise_disjoint_eEvent : Pairwise (Function.onFun Disjoint fun t : EIdx => eEvent t) := by
  intro t t' hne
  rw [Function.onFun, Set.disjoint_left]
  intro ξ h h'
  exact hne (eEvent_inj h h')

theorem lawZ_eEvent (W : Weights) (t : EIdx) : W.lawZ (eEvent t) = eWeight W t :=
  prop_4_5 W t.k t.i t.j t.one_le_k t.k_le_i

/-- The events `E^k_{ij}` almost surely cover. -/
theorem lawZ_iUnion_eEvent (W : Weights) : W.lawZ (⋃ t : EIdx, eEvent t) = 1 := by
  rw [measure_iUnion pairwise_disjoint_eEvent measurableSet_eEvent]
  simp only [lawZ_eEvent]
  exact eWeight_tsum W

theorem lawZ_decomp (W : Weights) {s : Set (ℤ → Step)} (hs : MeasurableSet s) :
    W.lawZ s = ∑' t : EIdx, W.lawZ (eEvent t ∩ s) := by
  have : IsProbabilityMeasure W.lawZ := inferInstance
  have hU : MeasurableSet (⋃ t : EIdx, eEvent t) := MeasurableSet.iUnion measurableSet_eEvent
  have hc : W.lawZ (⋃ t : EIdx, eEvent t)ᶜ = 0 :=
    (prob_compl_eq_zero_iff hU).2 (lawZ_iUnion_eEvent W)
  rw [← measure_inter_conull hc, Set.inter_iUnion]
  rw [measure_iUnion]
  · simp only [Set.inter_comm]
  · intro t t' hne
    exact (pairwise_disjoint_eEvent hne).mono Set.inter_subset_right Set.inter_subset_right
  · intro t
    exact hs.inter (measurableSet_eEvent t)



theorem lawZ_eEvent_inter (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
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
    have hmap := cor_4_8 W XDPKind.ldp X hX hBX Y hY hBY t.k t.i t.j t.one_le_k t.k_le_i hν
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



theorem lawZ_real_decomp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (B : Set ℤ) (hB : MeasurableSet B) :
    W.lawZ.real {ξ | X ξ 0 - X ξ (-1) ∈ B} =
      ∑' t : EIdx, (eWeight W t).toReal *
        (W.lawZ.prod W.lawZ).real {p | -(Y p.1 t.a) + X p.2 (t.b : ℤ) ∈ B} := by
  have hmX : ∀ m : ℤ, Measurable fun ξ => X ξ m := fun m => (measurable_pi_apply m).comp hX
  have hF : Measurable fun ξ => X ξ 0 - X ξ (-1) := (hmX 0).sub (hmX (-1))
  have hs : MeasurableSet {ξ | X ξ 0 - X ξ (-1) ∈ B} := hF hB
  have h1 := lawZ_decomp W hs
  simp only [lawZ_eEvent_inter W X hX hBX Y hY hBY _ hB] at h1
  have hterm : ∀ t : EIdx, eWeight W t * (W.lawZ.prod W.lawZ) {p | -(Y p.1 t.a) + X p.2 (t.b : ℤ) ∈ B}
      ≠ ⊤ := fun t => ENNReal.mul_ne_top (eWeight_ne_top W t) (measure_ne_top _ _)
  unfold Measure.real
  rw [h1, ENNReal.tsum_toReal_eq hterm]
  exact tsum_congr fun t => by rw [ENNReal.toReal_mul]



section Product

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem real_sub_le_of_nonneg {μ' : Measure Ω} [IsFiniteMeasure μ'] {U V : Ω → ℝ} (hV0 : 0 ≤ᵐ[μ'] V)
    (k : ℝ) : μ'.real {ω | k < (U - V) ω} ≤ μ'.real {ω | k < U ω} := by
  apply measureReal_le_of_ae
  filter_upwards [hV0] with ω h1
  simp only [Pi.zero_apply] at h1
  intro hω
  simp only [Pi.sub_apply] at hω ⊢
  linarith

/-- Tail and bound of a difference `P(ξ₁) - Q(ξ₂)` on the product space. -/
theorem prod_diff_tail {P Q : Ω → ℝ} (hP : Measurable P) (hQ : Measurable Q)
    (hQ0 : 0 ≤ᵐ[μ] Q) {ν c C : ℝ} (hν : 0 < ν) (hPt : TailLim μ P ν c)
    (hPb : ∀ k : ℝ, 1 ≤ k → μ.real {ω | k < P ω} ≤ C * k ^ (-ν)) :
    TailLim (μ.prod μ) (fun p => P p.1 - Q p.2) ν c ∧
      ∀ k : ℝ, 1 ≤ k → (μ.prod μ).real {p | k < P p.1 - Q p.2} ≤ C * k ^ (-ν) := by
  have hind := indepFun_prod (μ := μ) (ν := μ) hP hQ
  have hQ0' : 0 ≤ᵐ[μ.prod μ] fun p => Q p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hQ0
  have hQm : Measurable fun p : Ω × Ω => Q p.2 := hQ.comp measurable_snd
  refine ⟨?_, fun k hk => ?_⟩
  · exact TailLim.sub_nonneg hν hQm hQ0' hind (hPt.comp_fst)
  · have h1 := real_sub_le_of_nonneg (U := fun p : Ω × Ω => P p.1) hQ0' k
    have h2 : (μ.prod μ).real {p : Ω × Ω | k < P p.1} = μ.real {ω | k < P ω} :=
      prod_real_fst (s := {ω | k < P ω})
    exact (h1.trans_eq h2).trans (hPb k hk)

/-- Same with the roles of the coordinates exchanged: `Q(ξ₂) - P(ξ₁)`. -/
theorem prod_diff_tail_swap {P Q : Ω → ℝ} (hP : Measurable P) (hQ : Measurable Q)
    (hP0 : 0 ≤ᵐ[μ] P) {ν c C : ℝ} (hν : 0 < ν) (hQt : TailLim μ Q ν c)
    (hQb : ∀ k : ℝ, 1 ≤ k → μ.real {ω | k < Q ω} ≤ C * k ^ (-ν)) :
    TailLim (μ.prod μ) (fun p => Q p.2 - P p.1) ν c ∧
      ∀ k : ℝ, 1 ≤ k → (μ.prod μ).real {p | k < Q p.2 - P p.1} ≤ C * k ^ (-ν) := by
  have hind := (indepFun_prod (μ := μ) (ν := μ) hP hQ).symm
  have hP0' : 0 ≤ᵐ[μ.prod μ] fun p => P p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hP0
  have hPm : Measurable fun p : Ω × Ω => P p.1 := hP.comp measurable_fst
  refine ⟨?_, fun k hk => ?_⟩
  · exact TailLim.sub_nonneg hν hPm hP0' hind (hQt.comp_snd)
  · have h1 := real_sub_le_of_nonneg (U := fun p : Ω × Ω => Q p.2) hP0' k
    have h2 : (μ.prod μ).real {p : Ω × Ω | k < Q p.2} = μ.real {ω | k < Q ω} :=
      prod_real_snd (s := {ω | k < Q ω})
    exact (h1.trans_eq h2).trans (hQb k hk)

end Product



theorem cast_G (Y : (ℤ → Step) → ℕ → ℤ) (X : (ℤ → Step) → ℤ → ℤ) (p : (ℤ → Step) × (ℤ → Step))
    (a b : ℕ) :
    (((-(Y p.1 a) + X p.2 (b : ℤ) : ℤ)) : ℝ) =
      -((Y p.1 a : ℤ) : ℝ) - (-((X p.2 (b : ℤ) : ℤ) : ℝ)) := by
  push_cast; ring


end BipolarUniversality.Sec5
