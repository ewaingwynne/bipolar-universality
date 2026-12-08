module

public import BipolarUniversality.Internal.Lemma53.Domination
public import BipolarBusemann.Internal.Transport.Coupling
public import BipolarBusemann.Internal.Section4.Lemma412Prod

/-!
# Lemma 5.3, Step 2a (measure side): the time-reversed mirror walk

The sealed coupling `Transport.Psi` (`coup_law`) sends the law of the `Ω`-walk to the law of the `Ω*`-walk,
and `ae_mirrorPlaneIso` relates the plane maps of `ξ` and `Ψ ξ` by the mirror isomorphism.  The paper's
time-reversed walk `Ẑ(k) = -Z'(-k)` of the mirror map is `ZwalkN (pastSeq (Ψ ξ))`, and its increments
are i.i.d. with law `ν'`:

* `map_pastSeq`: `W.lawZ.map pastSeq = W.lawN`;
* `ZwalkN_pastSeq`: `ZwalkN (pastSeq η) n = -Zwalk η (-n)`;
* `map_revPsi`: `W.lawZ.map (revPsi) = W.dual.lawN` as an a.e.-measurable image, with `revPsi ξ = pastSeq (Ψ ξ)`;
* `domination_of_revPsi`: the planar domination from the single deterministic input
  `∀ᵐ ξ, ∀ n ≥ 1, X ξ 1 ≤ -n → n ≤ Nbound (revPsi ξ)` (conditional helper, distinct name).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BipolarUniversality.Lemma53

open BipolarBusemann BipolarBusemann.Internal.Section4

/-- The time-reversed walk increments of the mirror coupling: `ζ i = (Ψ ξ)(-i)`. -/
def revPsi (ξ : ℤ → Step) : ℕ → Step := pastSeq (Transport.Psi ξ)

theorem measurable_pastSeq : Measurable pastSeq :=
  Measurable.of_eval fun i => measurable_pi_apply _

theorem map_pastSeq (W : Weights) : W.lawZ.map pastSeq = W.lawN := by
  have hN : IsProbabilityMeasure W.lawN := by unfold Weights.lawN; infer_instance
  have h := map_lawZ_future_past W
  have hpair : Measurable (fun ξ : ℤ → Step => (shiftSeq ξ 0, pastSeq ξ)) :=
    (Measurable.of_eval fun i => measurable_pi_apply _).prodMk measurable_pastSeq
  have := congrArg (fun μ => μ.map Prod.snd) h
  rw [Measure.map_map measurable_snd hpair, Measure.map_snd_prod] at this
  rw [measure_univ, one_smul] at this
  exact this

theorem ZwalkN_pastSeq (η : ℤ → Step) (n : ℕ) : ZwalkN (pastSeq η) n = -Zwalk η (-(n : ℤ)) := by
  simp only [ZwalkN, Zwalk, pastSeq]
  by_cases hn : n = 0
  · subst hn; simp [incr]
  · have h0 : ¬ (0 ≤ -(n : ℤ)) := by omega
    rw [if_neg h0, neg_neg, incr]
    have : Finset.Ioc (-(n : ℤ)) 0 = (Finset.range n).image (fun i : ℕ => -(i : ℤ)) := by
      ext z
      simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h; exact ⟨(-z).toNat, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    rw [this, Finset.sum_image (fun a _ b _ h => by simpa using h)]

theorem aemeasurable_revPsi (W : Weights) : AEMeasurable revPsi W.lawZ :=
  measurable_pastSeq.comp_aemeasurable (Transport.aemeasurable_Psi W)

theorem map_revPsi (W : Weights) : W.lawZ.map revPsi = W.dual.lawN := by
  unfold revPsi
  have : (pastSeq ∘ Transport.Psi) = fun ξ => pastSeq (Transport.Psi ξ) := rfl
  rw [← this, ← AEMeasurable.map_map_of_aemeasurable measurable_pastSeq.aemeasurable
    (Transport.aemeasurable_Psi W), Transport.coup_law, map_pastSeq]

/-- Planar domination from the deterministic comparison `-X(1) ≤ Nbound` along the reversed mirror walk
(conditional helper; the hypothesis is the content of Steps 1 and 2a of the paper's proof). -/
theorem domination_of_revPsi (W : Weights) (X : (ℤ → Step) → ℤ → ℤ)
    (hpt : ∀ᵐ ξ ∂W.lawZ, ∀ n : ℕ, 1 ≤ n → X ξ 1 ≤ -(n : ℤ) → (n : ℕ∞) ≤ Nbound (revPsi ξ)) :
    DominationProp W X := by
  intro n hn
  rw [Measure.real, Measure.real]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  calc W.lawZ {ξ | X ξ 1 ≤ -(n : ℤ)}
      ≤ W.lawZ (revPsi ⁻¹' {ζ | (n : ℕ∞) ≤ Nbound ζ}) :=
        measure_mono_ae (hpt.mono fun ξ h hξ => h n hn hξ)
    _ ≤ (W.lawZ.map revPsi) {ζ | (n : ℕ∞) ≤ Nbound ζ} :=
        Measure.le_map_apply (aemeasurable_revPsi W) _
    _ = W.dual.lawN {ζ | (n : ℕ∞) ≤ Nbound ζ} := by rw [map_revPsi]

end BipolarUniversality.Lemma53
