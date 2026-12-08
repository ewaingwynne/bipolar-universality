/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Internal.LocalLimit.ExhaustOsc
public import BipolarBusemann.Infrastructure.Walk.Fluct.Reversal

/-!
# Expected visits of `L` before an upward crossing (Proposition 4.5, Steps 2-4)

For the `L`-coordinate of the one-sided walk under `W.lawN`, write `a ∈ ℕ` for a level and
* `Bset a n = {L_m ≥ 0 for all m ≤ n, L_n = a}` (the walks of `W^k_i(n)` of `paper.txt:L1744`),
* `Cset a n = {L_j ≤ a for all j ≤ n, L_n = a}` (their time-space reversals).

Time reversal (`measurePreserving_revSeq`) gives `P(Bset a n) = P(Cset a n)`.  Since `L` is upward
skip-free and a.s. unbounded above, the first time `L` exceeds `a` is `n + 1` for exactly one `n`
with `ζ ∈ Cset a n` and `ζ n = east`, so `ν(east) * ∑ₙ P(Cset a n) = 1` (this replaces Steps 4-5 of
the paper's proof and also gives finiteness of the sum).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Internal.Walk MeasureTheory
open scoped ENNReal

/-- The `L`-increments of a one-sided step sequence. -/
def Lseq (ζ : ℕ → Step) : ℕ → ℤ := fun i => Lstep (ζ i)

theorem measurable_Lseq : Measurable Lseq :=
  Measurable.of_eval fun i => (measurable_of_countable Lstep).comp (measurable_pi_apply i)

theorem map_Lseq (W : Weights) : W.lawN.map Lseq = iidLaw (W.nu.map Lstep) :=
  Measure.infinitePi_map_pi (μ := fun _ : ℕ => W.nu) (f := fun _ => Lstep)
    (fun _ => measurable_Lstep)

/-- `{L_m ≥ 0 for all m ≤ n, L_n = a}`. -/
def Bset (a n : ℕ) : Set (ℕ → ℤ) := {ω | (∀ m ≤ n, 0 ≤ walkSum m ω) ∧ walkSum n ω = a}

/-- `{L_j ≤ a for all j ≤ n, L_n = a}`. -/
def Cset (a n : ℕ) : Set (ℕ → ℤ) := {ω | (∀ j ≤ n, walkSum j ω ≤ a) ∧ walkSum n ω = a}

theorem depsBelow_Bset (a n : ℕ) : DepsBelow n (Bset a n) := by
  intro ω ω' h
  have hw : ∀ m ≤ n, walkSum m ω = walkSum m ω' := fun m hm =>
    walkSum_congr (fun l hl => h l (by omega))
  simp only [Bset, Set.mem_ofPred_eq]
  rw [hw n le_rfl]
  exact and_congr (forall_congr' fun m => imp_congr_right fun hm => by rw [hw m hm]) Iff.rfl

theorem depsBelow_Cset (a n : ℕ) : DepsBelow n (Cset a n) := by
  intro ω ω' h
  have hw : ∀ m ≤ n, walkSum m ω = walkSum m ω' := fun m hm =>
    walkSum_congr (fun l hl => h l (by omega))
  simp only [Cset, Set.mem_ofPred_eq]
  rw [hw n le_rfl]
  exact and_congr (forall_congr' fun m => imp_congr_right fun hm => by rw [hw m hm]) Iff.rfl

theorem measurableSet_Bset (a n : ℕ) : MeasurableSet (Bset a n) :=
  (depsBelow_Bset a n).measurableSet

theorem measurableSet_Cset (a n : ℕ) : MeasurableSet (Cset a n) :=
  (depsBelow_Cset a n).measurableSet

theorem depsBelow_preimage_Lseq {n : ℕ} {A : Set (ℕ → ℤ)} (hA : DepsBelow n A) :
    DepsBelow n (Lseq ⁻¹' A) := by
  intro ζ ζ' h
  have := hA (Lseq ζ) (Lseq ζ') (fun i hi => by simp only [Lseq]; rw [h i hi])
  simpa using this

/-- Time reversal turns `Bset` into `Cset`. -/
theorem revSeq_preimage_Bset (a n : ℕ) : revSeq n ⁻¹' Bset a n = Cset a n := by
  ext ω
  simp only [Set.mem_preimage, Bset, Cset, Set.mem_ofPred_eq]
  have hn : walkSum n (revSeq n ω) = walkSum n ω := by
    rw [walkSum_revSeq n ω n le_rfl]; simp
  constructor
  · rintro ⟨h1, h2⟩
    rw [hn] at h2
    refine ⟨fun j hj => ?_, h2⟩
    have := h1 (n - j) (by omega)
    rw [walkSum_revSeq n ω _ (by omega), show n - (n - j) = j by omega] at this
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun m hm => ?_, by rw [hn]; exact h2⟩
    rw [walkSum_revSeq n ω _ hm]
    have := h1 (n - m) (by omega)
    omega

theorem lawN_preimage_Lseq (W : Weights) {s : Set (ℕ → ℤ)} (hs : MeasurableSet s) :
    W.lawN (Lseq ⁻¹' s) = iidLaw (W.nu.map Lstep) s := by
  rw [← map_Lseq W, Measure.map_apply measurable_Lseq hs]

/-- Time reversal: `P(Bset a n) = P(Cset a n)`. -/
theorem lawN_Bset_eq_Cset (W : Weights) (a n : ℕ) :
    W.lawN (Lseq ⁻¹' Bset a n) = W.lawN (Lseq ⁻¹' Cset a n) := by
  rw [lawN_preimage_Lseq W (measurableSet_Bset a n), lawN_preimage_Lseq W (measurableSet_Cset a n),
    ← revSeq_preimage_Bset,
    (measurePreserving_revSeq (p := W.nu.map Lstep) n).measure_preimage
      (measurableSet_Bset a n).nullMeasurableSet]

/-- Independence of the step `ζ n` from an event depending on the first `n` steps. -/
theorem lawN_inter_step (W : Weights) {n : ℕ} {A : Set (ℕ → Step)} (hA : DepsBelow n A)
    (hAm : MeasurableSet A) (s : Step) :
    W.lawN (A ∩ {ζ | ζ n = s}) = W.lawN A * W.nuMass s := by
  have h1 : {ζ : ℕ → Step | ζ n = s} = shiftN n ⁻¹' {ζ | ζ 0 = s} := by
    ext ζ; simp [shiftN]
  have h2 : ({ζ : ℕ → Step | ζ 0 = s}) = (↑({0} : Finset ℕ) : Set ℕ).pi (fun _ => {s}) := by
    ext ζ; simp
  have hm : MeasurableSet {ζ : ℕ → Step | ζ 0 = s} :=
    (measurableSet_singleton s).preimage (measurable_pi_apply 0)
  have h3 : iidLaw W.nu {ζ : ℕ → Step | ζ 0 = s} = W.nuMass s := by
    rw [h2]
    have := Measure.infinitePi_pi (fun _ : ℕ => W.nu) (s := ({0} : Finset ℕ))
      (t := fun _ => {s}) (fun _ _ => measurableSet_singleton s)
    rw [this]; simp [nu_singleton]
  have e : W.lawN = iidLaw W.nu := rfl
  rw [h1, e, prob_inter_shiftN W.nu hA hAm Step.east hm, h3]

theorem lstep_le_one (s : Step) : Lstep s ≤ 1 := by
  cases s <;> simp

theorem eq_east_of_lstep_eq_one {s : Step} (h : Lstep s = 1) : s = .east := by
  cases s with
  | east => rfl
  | face x y => simp at h; omega

theorem exists_mem_D (a : ℕ) (ζ : ℕ → Step) (h : ∃ n, (a : ℤ) + 1 ≤ walkSum n (Lseq ζ)) :
    ∃ n, ζ ∈ Lseq ⁻¹' Cset a n ∧ ζ n = .east := by
  classical
  have hm : (a : ℤ) + 1 ≤ walkSum (Nat.find h) (Lseq ζ) := Nat.find_spec h
  have hmin : ∀ j < Nat.find h, walkSum j (Lseq ζ) ≤ a := fun j hj => by
    have := Nat.find_min h hj
    push Not at this
    omega
  have hm0 : Nat.find h ≠ 0 := by
    intro h0
    rw [h0] at hm
    simp at hm
    omega
  obtain ⟨n, hn⟩ : ∃ n, Nat.find h = n + 1 := Nat.exists_eq_succ_of_ne_zero hm0
  have hsucc : walkSum (n + 1) (Lseq ζ) = walkSum n (Lseq ζ) + Lstep (ζ n) := by
    rw [walkSum_succ]; rfl
  have hle := lstep_le_one (ζ n)
  have hn' := hmin n (by omega)
  rw [hn, hsucc] at hm
  have h1 : walkSum n (Lseq ζ) = a := by omega
  have h2 : Lstep (ζ n) = 1 := by omega
  refine ⟨n, ⟨fun j hj => ?_, h1⟩, eq_east_of_lstep_eq_one h2⟩
  exact hmin j (by omega)

/-- `ν(east) * ∑ₙ P(Cset a n) = 1`. -/
theorem tsum_lawN_Cset_mul (W : Weights) (a : ℕ) :
    ∑' n, W.lawN (Lseq ⁻¹' Cset a n) * W.nuMass .east = 1 := by
  have : IsProbabilityMeasure W.lawN := show IsProbabilityMeasure (iidLaw W.nu) from inferInstance
  set D : ℕ → Set (ℕ → Step) := fun n => Lseq ⁻¹' Cset a n ∩ {ζ | ζ n = .east} with hD
  have hCm : ∀ n, MeasurableSet (Lseq ⁻¹' Cset a n) := fun n =>
    measurable_Lseq (measurableSet_Cset a n)
  have hDm : ∀ n, MeasurableSet (D n) := fun n =>
    (hCm n).inter (measurable_pi_apply n (measurableSet_singleton _))
  have hDmeas : ∀ n, W.lawN (D n) = W.lawN (Lseq ⁻¹' Cset a n) * W.nuMass .east := fun n =>
    lawN_inter_step W (depsBelow_preimage_Lseq (depsBelow_Cset a n)) (hCm n) .east
  have hdisj : Pairwise (Function.onFun Disjoint D) := by
    intro n m hnm
    wlog hlt : n < m generalizing n m
    · exact (this hnm.symm (by omega)).symm
    refine Set.disjoint_left.2 fun ζ h1 h2 => ?_
    obtain ⟨⟨_, hn⟩, hne⟩ := h1
    obtain ⟨⟨hm, _⟩, _⟩ := h2
    have h3 := hm (n + 1) (by omega)
    have hsucc : walkSum (n + 1) (Lseq ζ) = walkSum n (Lseq ζ) + Lstep (ζ n) := by
      rw [walkSum_succ]; rfl
    have hne' : ζ n = .east := hne
    rw [hsucc, hn, hne'] at h3
    simp at h3
  have hae : ∀ᵐ ζ ∂W.lawN, ζ ∈ ⋃ n, D n := by
    have h := ae_exists_walkSum_ge (p := W.nu.map Lstep)
    have h' : ∀ᵐ ζ ∂W.lawN, ∀ x : ℤ, ∃ n, x ≤ walkSum n (Lseq ζ) :=
      ae_of_ae_map measurable_Lseq.aemeasurable (by rw [map_Lseq]; exact h)
    filter_upwards [h'] with ζ hζ
    obtain ⟨n, hn⟩ := exists_mem_D a ζ (hζ _)
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  have hU : W.lawN (⋃ n, D n) = 1 :=
    (prob_compl_eq_zero_iff (MeasurableSet.iUnion hDm)).1 (ae_iff.1 hae)
  rw [← hU, measure_iUnion hdisj hDm]
  exact tsum_congr fun n => (hDmeas n).symm

end BipolarUniversality.FuncEq
