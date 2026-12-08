module

public import Mathlib
public import BipolarUniversality.Internal.Sec7Base.WaldStep
public import BipolarBusemann.Internal.KMSW.Lemma218Hit
public import BipolarBusemann.Internal.KMSW.Lemma218Event
public import BipolarBusemann.Internal.Walk.Renewal
public import BipolarBusemann.Internal.Walk.StepLaw
public import BipolarBusemann.Infrastructure.Walk.Fluct.LadderLaw

/-!
# Stopping times of the encoding walk for Lemma 7.1 (Sec7Base)

On `ζ : ℕ → Step` (the one-sided increments `ζ i = ξ (i+1)`):

* `hitEq r ω`: the first `n ≥ 1` with `walkSum n ω = r` (the time `τ` for `ω = phiR ζ`);
* `tauS r ζ := hitEq r (phiR ζ)`, `sigS ζ := negTime (phiL ζ)` and `stopT r ζ := min (sigS ζ) (tauS r ζ)`
  are coordinate stopping times of the `Step`-valued sequence;
* `tauR r ξ = tauS r (twoToOne ξ)` and the event `eventR r` is read off `phiL (twoToOne ξ)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open BipolarBusemann BipolarBusemann.Internal.Walk BipolarBusemann.Infrastructure.Walk
  BipolarBusemann.Infrastructure.Walk.Fluct BipolarBusemann.Internal.LocalLimit

namespace BipolarUniversality.Sec7Base

/-- The first `n ≥ 1` with `walkSum n ω = r`. -/
def hitEq (r : ℕ) (ω : ℕ → ℤ) : ℕ∞ := ⨅ n ∈ {n : ℕ | 1 ≤ n ∧ walkSum n ω = (r : ℤ)}, (n : ℕ∞)

theorem hitEq_eq_coe_iff (r : ℕ) (ω : ℕ → ℤ) (k : ℕ) :
    hitEq r ω = (k : ℕ∞) ↔ 1 ≤ k ∧ walkSum k ω = (r : ℤ) ∧
      ∀ m : ℕ, 1 ≤ m → m < k → walkSum m ω ≠ (r : ℤ) := by
  classical
  constructor
  · intro h
    have hne : ∃ n : ℕ, 1 ≤ n ∧ walkSum n ω = (r : ℤ) := by
      by_contra hno
      have : hitEq r ω = ⊤ := by
        unfold hitEq
        refine iInf₂_eq_top.mpr fun n hn => absurd ⟨n, hn⟩ hno
      rw [this] at h
      exact ENat.natCast_ne_top k h.symm
    let m0 := Nat.find hne
    have hm0 : 1 ≤ m0 ∧ walkSum m0 ω = (r : ℤ) := Nat.find_spec hne
    have hmin : ∀ m : ℕ, 1 ≤ m → walkSum m ω = (r : ℤ) → m0 ≤ m :=
      fun m h1 h2 => Nat.find_min' hne ⟨h1, h2⟩
    have htau : hitEq r ω = (m0 : ℕ∞) := by
      apply le_antisymm
      · exact iInf₂_le (f := fun (n : ℕ) (_ : n ∈ {n : ℕ | 1 ≤ n ∧ walkSum n ω = (r : ℤ)}) =>
          (n : ℕ∞)) m0 hm0
      · refine le_iInf₂ fun m hm => ?_
        exact Nat.cast_le.mpr (hmin m hm.1 hm.2)
    have hk : k = m0 := by rw [htau] at h; exact (Nat.cast_injective h).symm
    refine ⟨hk ▸ hm0.1, hk ▸ hm0.2, fun m h1 h2 h3 => ?_⟩
    have := hmin m h1 h3
    omega
  · rintro ⟨h1, h2, h3⟩
    apply le_antisymm
    · exact iInf₂_le (f := fun (n : ℕ) (_ : n ∈ {n : ℕ | 1 ≤ n ∧ walkSum n ω = (r : ℤ)}) =>
        (n : ℕ∞)) k ⟨h1, h2⟩
    · refine le_iInf₂ fun m hm => ?_
      refine Nat.cast_le.mpr ?_
      by_contra hlt
      exact h3 m hm.1 (by omega) hm.2

theorem isCoordStoppingTime_hitEq (r : ℕ) : IsCoordStoppingTime (hitEq r) := by
  intro n ω ω' h
  simp only [Set.mem_ofPred_eq, hitEq_eq_coe_iff]
  have e : ∀ m, m ≤ n → walkSum m ω = walkSum m ω' := fun m hm =>
    walkSum_congr fun i hi => h i (by omega)
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (e n le_rfl) ▸ h2, fun m hm1 hm2 => (e m hm2.le) ▸ h3 m hm1 hm2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (e n le_rfl).symm ▸ h2, fun m hm1 hm2 => (e m hm2.le).symm ▸ h3 m hm1 hm2⟩

/-- The `n`-th hitting time of level `-r` by the second coordinate, on one-sided increments. -/
def tauS (r : ℕ) (ζ : ℕ → Step) : ℕ∞ := hitEq r (phiR' ζ)
where
  phiR' (ζ : ℕ → Step) : ℕ → ℤ := fun i => -(Rstep (ζ i))

/-- The first time the first coordinate is negative. -/
def sigS (ζ : ℕ → Step) : ℕ∞ := negTime (phiL ζ)

/-- The stopping time `τ ∧ σ`. -/
def stopT (r : ℕ) (ζ : ℕ → Step) : ℕ∞ := min (sigS ζ) (tauS r ζ)

theorem walkSum_phiR' (ζ : ℕ → Step) (j : ℕ) : walkSum j (tauS.phiR' ζ) = -(ZwalkN ζ j).2 := by
  simp [walkSum, tauS.phiR', ZwalkN, Rstep, Prod.snd_sum, Finset.sum_neg_distrib]

theorem tauR_eq_tauS (r : ℕ) (ξ : ℤ → Step) : tauR r ξ = tauS r (twoToOne ξ) := by
  have hs : {n : ℕ | 1 ≤ n ∧ (Zwalk ξ n).2 = -(r : ℤ)} =
      {n : ℕ | 1 ≤ n ∧ walkSum n (tauS.phiR' (twoToOne ξ)) = (r : ℤ)} := by
    ext n
    simp only [Set.mem_ofPred_eq, Zwalk_twoToOne, walkSum_phiR']
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  unfold tauR tauS hitEq
  rw [hs]

theorem isCoordStoppingTime_comp {τ : (ℕ → ℤ) → ℕ∞} (hτ : IsCoordStoppingTime τ) (g : Step → ℤ) :
    IsCoordStoppingTime (fun ζ : ℕ → Step => τ (fun i => g (ζ i))) := by
  intro n ζ ζ' h
  exact hτ n _ _ fun i hi => by simp [h i hi]

theorem isCoordStoppingTime_sigS : IsCoordStoppingTime sigS :=
  isCoordStoppingTime_comp (g := Lstep) isCoordStoppingTime_negTime

theorem isCoordStoppingTime_tauS (r : ℕ) : IsCoordStoppingTime (tauS r) :=
  isCoordStoppingTime_comp (τ := hitEq r) (g := fun s => -(Rstep s)) (isCoordStoppingTime_hitEq r)

theorem isCoordStoppingTime_min {α : Type*} {a b : (ℕ → α) → ℕ∞} (ha : IsCoordStoppingTime a)
    (hb : IsCoordStoppingTime b) : IsCoordStoppingTime (fun ω => min (a ω) (b ω)) := by
  have key : ∀ (T : (ℕ → α) → ℕ∞), IsCoordStoppingTime T → ∀ i : ℕ, ∀ ω ω' : ℕ → α,
      (∀ k < i, ω k = ω' k) → (T ω ≤ i ↔ T ω' ≤ i) := by
    intro T hT i ω ω' h
    rw [← not_lt, ← not_lt]
    exact not_congr (lt_congr_of_stopping hT i h)
  intro n ω ω' h
  have hle : ∀ T : (ℕ → α) → ℕ∞, IsCoordStoppingTime T → ∀ i, i ≤ n →
      (T ω ≤ i ↔ T ω' ≤ i) := fun T hT i hi => key T hT i ω ω' fun k hk => h k (by omega)
  simp only [Set.mem_ofPred_eq]
  have e1 : ∀ i, i ≤ n → (min (a ω) (b ω) ≤ (i : ℕ∞) ↔ min (a ω') (b ω') ≤ (i : ℕ∞)) := by
    intro i hi
    rw [min_le_iff, min_le_iff, hle a ha i hi, hle b hb i hi]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using e1 0 le_rfl
  · have : ∀ ω'' : ℕ → α, min (a ω'') (b ω'') = (n : ℕ∞) ↔
        (min (a ω'') (b ω'') ≤ (n : ℕ∞) ∧ ¬ min (a ω'') (b ω'') ≤ ((n - 1 : ℕ) : ℕ∞)) := by
      intro ω''
      constructor
      · intro h'; refine ⟨h'.le, ?_⟩
        rw [h']
        have : ((n - 1 : ℕ) : ℕ∞) < n := by exact_mod_cast Nat.sub_lt hn one_pos
        exact not_le.2 this
      · rintro ⟨h1, h2⟩
        refine le_antisymm h1 ?_
        by_contra hlt
        rw [not_le] at hlt
        apply h2
        have : (min (a ω'') (b ω'')) < n := hlt
        have hne : min (a ω'') (b ω'') ≠ ⊤ := ne_top_of_lt this
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
        rw [← hm] at this ⊢
        have : m < n := by exact_mod_cast this
        exact_mod_cast (by omega : m ≤ n - 1)
    rw [this ω, this ω', e1 n le_rfl, e1 (n - 1) (by omega)]

theorem isCoordStoppingTime_stopT (r : ℕ) : IsCoordStoppingTime (stopT r) :=
  isCoordStoppingTime_min isCoordStoppingTime_sigS (isCoordStoppingTime_tauS r)

end BipolarUniversality.Sec7Base

end
