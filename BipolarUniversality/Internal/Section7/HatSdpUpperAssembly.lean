module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatSdpUpperCore
public import BipolarUniversality.Internal.Section7.HatPairLaw
public import BipolarUniversality.Frozen.Defs.dS
public import BipolarUniversality.Frozen.Defs.gammaOf

/-!
# Section 7: Lemma 7.8, Step 2 and assembly (conditional on Step 1)

`paper.txt:L4946-5017`.  `lemma_7_8_of_step1`: assuming the statement of Step 1 (`hat_sdp_step1`, with
`ε/2`), the Lemma 7.8 statement holds with `2A`.  The proof does not couple the hat cell with its reversal:
the law (7.7) of the marked pair (`lemma_7_4_law`) is invariant, up to the mark law, under reversal +
reflection (`tsum_bad_le`), and a class with some `a ≤ b` with `SrcOK b`, `SnkOK a` has source-sink
distance `≤ 2N` (`sdp_le_of_srcOK_snkOK`, planarity).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarUniversality MeasureTheory
open scoped ENNReal NNReal

/-- Step 1's event, with the distance bound `N`. -/
def Step1Ev (r N : ℕ) : Set (ℕ → Step) :=
  {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
    ∃ b : ℕ, zHatIdx ζ (stageN ζ k) ≤ b ∧ b ≤ (stageN ζ k).UL.length ∧
      ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → ulVtx (stageN ζ k) b = some y.1 →
        XDPKind.sdp.dist x y ≤ (((N : ℕ) : ℕ∞) : WithBot ℕ∞)}

/-- The event of Lemma 7.8 with the bound `N`. -/
def Lemma78Ev (r N : ℕ) : Set (ℕ → Step) :=
  {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
    ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → y.1 = endId ζ k true →
      XDPKind.sdp.dist x y ≤ (((N : ℕ) : ℕ∞) : WithBot ℕ∞)}

/-- On the event of Step 1 the marked pair of the hat cell lies in `G1`. -/
theorem step1Ev_mem_G1 {r N : ℕ} {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1)
    (h : ζ ∈ Step1Ev r N) {p : MRightMarked r} (hp : HatPairIs r ζ p) : p ∈ G1set N r := by
  obtain ⟨k, hk, b, hzb, hbl, hdist⟩ := h
  obtain ⟨k', hk', hKR, hlen⟩ := hp
  have hkk : k = k' := by
    have := hk.symm.trans hk'
    have h2 : k + 1 = k' + 1 := by exact_mod_cast this
    omega
  subst hkk
  have hl := UL_length_of_KReps (KState.good_stageN ζ k) hKR
  refine ⟨b, by omega, by omega, srcOK_of_stage hL hKR (by omega) N hdist⟩

/-- Outside `BadSet`, the hat pair has source-sink distance `≤ N + N`. -/
theorem lemma78Ev_of_not_bad {r N : ℕ} {ζ : ℕ → Step} (hL : ∀ j, 0 ≤ (ZwalkN ζ j).1)
    {p : MRightMarked r} (hp : HatPairIs r ζ p) (hb : p ∉ BadSet N r) : ζ ∈ Lemma78Ev r (N + N) := by
  obtain ⟨k, hk, hKR, -⟩ := hp
  simp only [BadSet, Set.mem_ofPred_eq, not_not] at hb
  obtain ⟨a, b, hab, hbl, hS, hT⟩ := hb
  exact ⟨k, hk, sdp_le_of_srcOK_snkOK hL hKR hab hbl hS hT⟩


open Classical in
/-- **Lemma 7.8, conditional on Step 1.** -/
theorem lemma_7_8_of_step1 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    (ε : ℝ) (hε : 0 < ε)
    (hstep1 : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 1 < A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - ε ≤ μ.real {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        ∃ b : ℕ, zHatIdx ζ (stageN ζ k) ≤ b ∧ b ≤ (stageN ζ k).UL.length ∧
          ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → ulVtx (stageN ζ k) b = some y.1 →
            XDPKind.sdp.dist x y ≤ (((⌊A * (r : ℝ) ^ (2 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)}) :
    ∃ A : ℝ, 1 < A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - ε ≤ μ.real {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → y.1 = endId ζ k true →
          XDPKind.sdp.dist x y ≤ (((⌊A * (r : ℝ) ^ (2 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)} := by
  obtain ⟨A, hA1, hA⟩ := hstep1 (ε / 2) (by positivity)
  refine ⟨2 * A, by linarith, fun r hr => ?_⟩
  set N : ℕ := ⌊A * (r : ℝ) ^ (2 / dS (gammaOf W))⌋₊ with hN
  have hprob := quadLaw_isProb W hμ
  have hlaw := lemma_7_4_law W μ hμ r hr
  have hae := Internal.Section4.ae_qbGood W hμ
  have hcount : Countable (MRightMarked r) := by
    unfold MRightMarked; infer_instance
  have hdisj : Pairwise (Function.onFun Disjoint (hatSet r hr)) := fun p p' hpp' =>
    Set.disjoint_left.2 fun ζ h h' => hpp' (hatSet_unique r hr h h')
  -- the mass `ν{p}` and `μ (hatSet p)`
  have hmu : ∀ p : MRightMarked r, μ (hatSet r hr p) = uTiltedLaw W r {p} := fun p => by
    rw [← (hlaw.1 p)]
    exact (measure_congr (Filter.eventuallyEqSet_iff.2 (hae.mono fun ζ hg =>
      hatPairIs_iff r hr hg p))).symm
  -- family of sets indexed by a set of marked classes
  let T : Set (MRightMarked r) → MRightMarked r → Set (ℕ → Step) :=
    fun S p => hatSet r hr p ∩ {_ζ | p ∈ S}
  have hTm : ∀ S p, MeasurableSet (T S p) := fun S p =>
    (measurableSet_hatSet r hr p).inter (MeasurableSet.const _)
  have hTd : ∀ S, Pairwise (Function.onFun Disjoint (T S)) := fun S p p' hpp' =>
    (hdisj hpp').mono Set.inter_subset_left Set.inter_subset_left
  have hTmass : ∀ S, μ (⋃ p, T S p) = ∑' p, (if p ∈ S then uTiltedLaw W r {p} else 0) := fun S => by
    rw [measure_iUnion (hTd S) (hTm S)]
    refine tsum_congr fun p => ?_
    by_cases hp : p ∈ S
    · simp [T, hp, hmu p]
    · simp [T, hp]
  -- the ν-mass bookkeeping
  set ν := uTiltedLaw W r with hν
  have hν1 : ∀ p, ν {p} = (uTiltedTotal W r)⁻¹ * uTiltedMass W p := uTiltedLaw_singleton W r
  have hcore := tsum_bad_le W N hr
  have hbad : ∑' p, (if p ∈ BadSet N r then ν {p} else 0) ≤
      2 * ∑' p, (if p ∈ G1set N r then 0 else ν {p}) := by
    have e1 : ∀ p : MRightMarked r, (if p ∈ BadSet N r then ν {p} else 0) =
        (uTiltedTotal W r)⁻¹ * (if p ∈ BadSet N r then uTiltedMass W p else 0) := fun p => by
      split_ifs <;> simp [hν1]
    have e2 : ∀ p : MRightMarked r, (if p ∈ G1set N r then 0 else ν {p}) =
        (uTiltedTotal W r)⁻¹ * (if p ∈ G1set N r then 0 else uTiltedMass W p) := fun p => by
      split_ifs <;> simp [hν1]
    simp_rw [e1, e2]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, mul_left_comm]
    exact mul_le_mul_right hcore _
  -- the failure mass of Step 1 is at most `ε / 2`
  have hG1 : ∑' p, (if p ∈ G1set N r then 0 else ν {p}) ≤ ENNReal.ofReal (ε / 2) := by
    set S : Set (MRightMarked r) := (G1set N r)ᶜ with hS
    have e : ∀ p : MRightMarked r, (if p ∈ G1set N r then 0 else ν {p}) =
        (if p ∈ S then ν {p} else 0) := fun p => by
      by_cases hp : p ∈ G1set N r <;> simp [hS, hp]
    rw [tsum_congr e]
    refine (le_of_eq (by convert (hTmass S).symm)).trans ?_
    have hE := hA r hr
    have hbadnull : μ {ζ | ¬ Internal.Section4.QbGood ζ} = 0 := ae_iff.1 hae
    have hdis : AEDisjoint μ (Step1Ev r N) (⋃ p, T S p) := by
      refine measure_mono_null (fun ζ hζ => ?_) hbadnull
      by_contra hg
      have hg' : Internal.Section4.QbGood ζ := not_not.1 hg
      obtain ⟨hE1, hT⟩ := hζ
      obtain ⟨p, hpT⟩ := Set.mem_iUnion.1 hT
      obtain ⟨hpS, hpS'⟩ := hpT
      exact hpS' (step1Ev_mem_G1 hg'.1 hE1 ((hatPairIs_iff r hr hg' p).2 hpS))
    have hunion := measure_union₀ (MeasurableSet.iUnion (hTm S)).nullMeasurableSet hdis
    have hle : μ (Step1Ev r N) + μ (⋃ p, T S p) ≤ 1 := by
      rw [← hunion]
      calc μ (Step1Ev r N ∪ ⋃ p, T S p) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have hfin : μ (Step1Ev r N) ≠ ⊤ := measure_ne_top _ _
    have hb : μ (⋃ p, T S p) ≤ 1 - μ (Step1Ev r N) := ENNReal.le_sub_of_add_le_left hfin hle
    have hreal : (1 : ℝ) - ε / 2 ≤ (μ (Step1Ev r N)).toReal := hE
    calc μ (⋃ p, T S p) ≤ 1 - μ (Step1Ev r N) := hb
      _ = ENNReal.ofReal (1 - (μ (Step1Ev r N)).toReal) := by
          rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
            ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal (by linarith)
  -- the failure set of Lemma 7.8 with bound `N + N`
  have hFc : μ (Lemma78Ev r (N + N))ᶜ ≤ ENNReal.ofReal ε := by
    have hbadnull : μ {ζ | ¬ Internal.Section4.QbGood ζ} = 0 := ae_iff.1 hae
    have hsub : (Lemma78Ev r (N + N))ᶜ ⊆ (⋃ p, T (BadSet N r) p) ∪ {ζ | ¬ Internal.Section4.QbGood ζ} := by
      intro ζ hζ
      by_cases hg : Internal.Section4.QbGood ζ
      · left
        obtain ⟨p, hp⟩ := exists_hatSet_of_good r hr hg
        have hpI := (hatPairIs_iff r hr hg p).2 hp
        by_cases hpb : p ∈ BadSet N r
        · exact Set.mem_iUnion.2 ⟨p, hp, hpb⟩
        · exact absurd (lemma78Ev_of_not_bad hg.1 hpI hpb) hζ
      · right; exact hg
    calc μ (Lemma78Ev r (N + N))ᶜ ≤ μ ((⋃ p, T (BadSet N r) p) ∪ {ζ | ¬ Internal.Section4.QbGood ζ}) :=
          measure_mono hsub
      _ ≤ μ (⋃ p, T (BadSet N r) p) + μ {ζ | ¬ Internal.Section4.QbGood ζ} := measure_union_le _ _
      _ = μ (⋃ p, T (BadSet N r) p) := by rw [hbadnull, add_zero]
      _ = ∑' p, (if p ∈ BadSet N r then ν {p} else 0) := hTmass _
      _ ≤ 2 * ∑' p, (if p ∈ G1set N r then 0 else ν {p}) := hbad
      _ ≤ 2 * ENNReal.ofReal (ε / 2) := by gcongr
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  -- monotonicity in the bound
  have hNN : N + N ≤ ⌊2 * A * (r : ℝ) ^ (2 / dS (gammaOf W))⌋₊ := by
    have hx : 0 ≤ A * (r : ℝ) ^ (2 / dS (gammaOf W)) := by
      have : 0 ≤ A := by linarith
      positivity
    rw [← two_mul]
    refine Nat.le_floor ?_
    push_cast
    have := Nat.floor_le hx
    rw [mul_assoc]
    linarith
  have hsubF : Lemma78Ev r (N + N) ⊆ {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → y.1 = endId ζ k true →
          XDPKind.sdp.dist x y ≤
            (((⌊2 * A * (r : ℝ) ^ (2 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)} := by
    rintro ζ ⟨k, hk, hd⟩
    refine ⟨k, hk, fun x y hx hy => (hd x y hx hy).trans ?_⟩
    exact_mod_cast hNN
  have hcompl := measure_univ_le_add_compl (μ := μ) (Lemma78Ev r (N + N))
  rw [measure_univ] at hcompl
  have h1 : 1 ≤ μ (Lemma78Ev r (N + N)) + ENNReal.ofReal ε := hcompl.trans (add_le_add le_rfl hFc)
  have h2 : (1 : ℝ) ≤ (μ (Lemma78Ev r (N + N))).toReal + ε := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) h1
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le,
      ENNReal.toReal_one] at this
  have h3 : μ.real (Lemma78Ev r (N + N)) ≤ μ.real {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → y.1 = endId ζ k true →
          XDPKind.sdp.dist x y ≤
            (((⌊2 * A * (r : ℝ) ^ (2 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)} :=
    measureReal_mono hsubF
  have : μ.real (Lemma78Ev r (N + N)) = (μ (Lemma78Ev r (N + N))).toReal := rfl
  linarith

end BipolarUniversality.Section7

end
