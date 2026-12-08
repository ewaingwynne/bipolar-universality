/- Ported from directed-distance-ust (author's project),
DirectedUST/Infrastructure/LimitTheory/HeavyTail/HalfPathWindow.lean; changes: exponent `3/2 -> α`
(explicit argument of `halfPath`, `tendstoInDistribution_cutoff_halfPath`), `localWindow_halfPath`,
`finiteCutoffWindows_halfPath`, `measurable_halfPath` not repeated (they live in `Basic`), namespace
`DirectedUST.Infrastructure.HeavyTail -> BipolarUniversality.StableFCLT`. -/
module

public import BipolarUniversality.Infrastructure.StableFCLT.WindowLimit
public import BipolarUniversality.Infrastructure.StableFCLT.Cutoff

/-!
# Stable FCLT packet P4: relating the half-line path to the window path

`tendstoInDistribution_cutoff_halfPath`: window convergence to a limit without fixed discontinuity
before `T` gives convergence in distribution of the cutoff tuples of `halfPath α ζ k`.  (The
identities `localWindow_halfPath`, `finiteCutoffWindows_halfPath` and `measurable_halfPath` are in
`Basic`.)
-/

open MeasureTheory ProbabilityTheory Filter
open DirectedDistances.Probability
open scoped Topology

namespace BipolarUniversality.StableFCLT

@[expose] public section

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Window convergence to a limit with no fixed discontinuity before `T` gives convergence of the
cutoff tuples of `halfPath α ζ k` (for `N + 1 < T`) to the cutoff factor of the limit. -/
theorem tendstoInDistribution_cutoff_halfPath (P : Measure Ω) [IsProbabilityMeasure P]
    (α : ℝ) (ζ : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (ζ j)) (N : ℕ) {T : ℝ} (hT : (N : ℝ) + 1 < T)
    (ν : ProbabilityMeasure (J1WindowD T (pos_of_cutoff_lt hT)))
    (hW : TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) => scaledPartialSumWindow ζ α n (pos_of_cutoff_lt hT) ω) atTop
      (id : J1WindowD T (pos_of_cutoff_lt hT) → J1WindowD T (pos_of_cutoff_lt hT)) (fun _ => P)
      (ν : Measure (J1WindowD T (pos_of_cutoff_lt hT))))
    (hcont : ∀ t : J1Window T, (t : ℝ) < T →
      (ν : Measure (J1WindowD T (pos_of_cutoff_lt hT))) {x | ¬ ContinuousAt x.path.1 t} = 0) :
    TendstoInDistribution (fun (k : ℕ) (ω : Ω) => finiteCutoffWindows N (halfPath α ζ k ω)) atTop
      (id : LocalCutoffTuple N → LocalCutoffTuple N) (fun _ => P)
      ((ν.map (cutoffFactor N hT) : ProbabilityMeasure (LocalCutoffTuple N)) :
        Measure (LocalCutoffTuple N)) where
  forall_aemeasurable k :=
    ((finiteCutoffWindows_measurable N).comp (measurable_halfPath α ζ hm k)).aemeasurable
  aemeasurable_limit := measurable_id.aemeasurable
  tendsto := by
    have hid : (⟨((ν.map (cutoffFactor N hT) : ProbabilityMeasure (LocalCutoffTuple N)) :
        Measure (LocalCutoffTuple N)).map id, inferInstance⟩ :
        ProbabilityMeasure (LocalCutoffTuple N)) = ν.map (cutoffFactor N hT) :=
      Subtype.ext Measure.map_id
    rw [hid]
    have hid' : (⟨(ν : Measure (J1WindowD T (pos_of_cutoff_lt hT))).map id, inferInstance⟩ :
        ProbabilityMeasure (J1WindowD T (pos_of_cutoff_lt hT))) = ν :=
      Subtype.ext Measure.map_id
    have hT' := hW.tendsto
    rw [hid'] at hT'
    have hae : ∀ᵐ x ∂(ν : Measure (J1WindowD T (pos_of_cutoff_lt hT))),
        ContinuousAt (cutoffFactor N hT) x := by
      have hc : ∀ i : Fin (N + 1), ∀ᵐ x ∂(ν : Measure (J1WindowD T (pos_of_cutoff_lt hT))),
          ContinuousAt x.path.1
            (⟨(i.val : ℝ) + 1, by positivity, (cutoff_index_lt hT i).le⟩ : J1Window T) := by
        intro i
        rw [ae_iff]
        exact hcont _ (cutoff_index_lt hT i)
      filter_upwards [ae_all_iff.2 hc] with x hx
      exact continuousAt_cutoffFactor N hT x hx
    have h := tendsto_map_of_ae_continuousAt _ ν hT' (cutoffFactor N hT)
      (measurable_cutoffFactor N hT) hae
    refine h.congr fun k => ?_
    apply Subtype.ext
    change (P.map (scaledPartialSumWindow ζ α k (pos_of_cutoff_lt hT))).map
      (cutoffFactor N hT) = P.map (fun ω => finiteCutoffWindows N (halfPath α ζ k ω))
    rw [Measure.map_map (measurable_cutoffFactor N hT)
      (measurable_scaledPartialSumWindow ζ hm α k (pos_of_cutoff_lt hT))]
    congr 1

end

end

end BipolarUniversality.StableFCLT
