module

public import Mathlib
public import BipolarBusemann.Frozen.Anchors.lemma_3_11
public import BipolarBusemann.Infrastructure.Brownian.WienerProduct

/-!
# Section 7: portmanteau transfer of the conditioned FCLT (`lemma_3_11`) to closed events

The sealed `lemma_3_11` gives convergence in law of the rescaled quadrant walk to the conditioned limit
path in `UniformOnFun ℝ≥0 (ℝ × ℝ) {K | IsCompact K}` (`HatPathSp`).  This file records that this path space is
pseudo-metrizable (so the portmanteau theorem applies), two families of closed events

* `hatLowerGE K c = {f | ∀ t ∈ K, c ≤ f₂(t)}`,
* `hatReachLE K c = {f | ∀ η > 0, ∃ t ∈ K, f₂(t) ≤ c + η}` (for compact `K`),

and `hat_limsup_closed`: for every closed `F` and `δ > 0`, eventually in `n`,
`μ{diffusiveWalk n ∈ F} ≤ P{conditionedLimitPath ∈ F} + δ`, on the product Wiener space of four Brownian
motions.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Infrastructure.Brownian

/-- The path space of Lemma 3.11. -/
abbrev HatPathSp : Type := UniformOnFun ℝ≥0 (ℝ × ℝ) {K : Set ℝ≥0 | IsCompact K}

instance instHatPathSpPseudoMetrizable : TopologicalSpace.PseudoMetrizableSpace HatPathSp := by
  have : (uniformity HatPathSp).IsCountablyGenerated :=
    UniformOnFun.isCountablyGenerated_uniformity (t := fun n : ℕ => Set.Icc (0 : ℝ≥0) n)
      {K : Set ℝ≥0 | IsCompact K} (fun n => isCompact_Icc)
      (fun a b h => Set.Icc_subset_Icc le_rfl (by exact_mod_cast h))
      (fun s hs => by
        obtain ⟨C, hC⟩ := hs.isBounded.bddAbove
        refine ⟨⌈C⌉₊, fun x hx => ⟨bot_le, ?_⟩⟩
        exact (hC hx).trans (Nat.le_ceil C))
  exact UniformSpace.pseudoMetrizableSpace

theorem continuous_hatEvalSnd (t : ℝ≥0) :
    Continuous fun f : HatPathSp => (UniformOnFun.toFun _ f t).2 := by
  have := (UniformOnFun.uniformContinuous_eval_of_mem (ℝ × ℝ) {K : Set ℝ≥0 | IsCompact K}
    (Set.mem_singleton t) (isCompact_singleton (x := t))).continuous
  exact continuous_snd.comp this

/-- Paths whose second coordinate stays `≥ c` on `K`. -/
def hatLowerGE (K : Set ℝ≥0) (c : ℝ) : Set HatPathSp :=
  {f | ∀ t ∈ K, c ≤ (UniformOnFun.toFun _ f t).2}

theorem isClosed_hatLowerGE (K : Set ℝ≥0) (c : ℝ) : IsClosed (hatLowerGE K c) := by
  have : hatLowerGE K c = ⋂ t ∈ K, {f : HatPathSp | c ≤ (UniformOnFun.toFun _ f t).2} := by
    ext f; simp [hatLowerGE]
  rw [this]
  exact isClosed_biInter fun t _ => isClosed_le continuous_const (continuous_hatEvalSnd t)

/-- Paths whose second coordinate gets within every `η > 0` of `c` (from below) somewhere on `K`. -/
def hatReachLE (K : Set ℝ≥0) (c : ℝ) : Set HatPathSp :=
  {f | ∀ η : ℝ, 0 < η → ∃ t ∈ K, (UniformOnFun.toFun _ f t).2 ≤ c + η}

theorem isClosed_hatReachLE {K : Set ℝ≥0} (hK : IsCompact K) (c : ℝ) :
    IsClosed (hatReachLE K c) := by
  refine isClosed_of_closure_subset fun f hf η hη => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hf
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn] at hlim
  have h := hlim K hK
  rw [Metric.tendstoUniformlyOn_iff] at h
  obtain ⟨n, hn⟩ := (h (η / 2) (by linarith)).exists
  obtain ⟨t, htK, ht⟩ := hu n (η / 2) (by linarith)
  refine ⟨t, htK, ?_⟩
  have h1 := hn t htK
  simp only [Function.comp_apply] at h1
  have h2 : dist ((UniformOnFun.toFun {K : Set ℝ≥0 | IsCompact K} f t).2)
      ((UniformOnFun.toFun {K : Set ℝ≥0 | IsCompact K} (u n) t).2) < η / 2 :=
    lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_right _ _) h1
  rw [Real.dist_eq] at h2
  have := (abs_lt.1 h2).2
  linarith

/-- **Portmanteau for `lemma_3_11`** (closed events): eventually in `n`,
`μ{diffusiveWalk n ∈ F} ≤ P{conditionedLimitPath ∈ F} + δ`, with the limit built on the product Wiener
space of four independent Brownian motions. -/
theorem hat_limsup_closed (W : Weights) (μ : Measure (ℕ → Step)) [IsProbabilityMeasure μ]
    (hμ : IsQuadrantLaw W 0 μ) {F : Set HatPathSp} (hF : IsClosed F) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      μ.real {ζ | (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
          (diffusiveWalk W.sigmaL W.sigmaR n ζ) : HatPathSp) ∈ F} ≤
        w4Measure.real {ω | (UniformOnFun.ofFun {K : Set ℝ≥0 | IsCompact K}
            (conditionedLimitPath W.rho w4B ω) : HatPathSp) ∈ F} + δ := by
  have h := lemma_3_11 W μ hμ w4Measure w4B isBrownianReal_w4B continuous_w4B iIndepFun_w4B
  have h2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF
  simp only [ProbabilityMeasure.coe_mk] at h2
  have hF' : MeasurableSet F := hF.measurableSet
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hF'] at h2
  have h4 := Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt h2 (ENNReal.lt_add_right
    (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hδ).ne'))
  filter_upwards [h4] with n hn
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hF'] at hn
  have hn' := hn.le
  rw [← ENNReal.ofReal_toReal (measure_ne_top w4Measure _),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le] at hn'
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hn'

end BipolarUniversality.Section7

end
