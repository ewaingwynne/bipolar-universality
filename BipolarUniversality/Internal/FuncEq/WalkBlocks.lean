/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Internal.Section4.ZhatLawMain
public import BipolarBusemann.Infrastructure.Walk.CondWalk.Unique

/-!
# Block operators for the first excursion of `Ẑ` (packet P6b, walk level)

`Ẑ = p ++ [east] ++ Ẑ'` where `p` is the first piece of the walk (a nonnegative word, ended by a jump below `0`)
and `Ẑ'` is an independent copy.  For a measure `M` on `ℕ → Step` and a level `ℓ`,
`blockOp W ℓ M` is `∑_{p ∈ NN_ℓ} ν(p) · (law of p ++ [east] ++ ·) ⋆ M` (`NN_ℓ`: nonnegative words ending at
level `ℓ`); `gamOp W M = ∑_ℓ ν(L < -ℓ) · blockOp W ℓ M` is the full first-piece operator.

* `blockOp_succ`: `T_{ℓ+1} = ν(east) · T_ℓ ∘ T_0` (last exit from levels `≤ ℓ`; bijection `append_east_*`).
* `gam_unique`: the fixed points of `gamOp` are determined on cylinders by their total mass.
* `blockOp_eq_of_fixed`: a probability fixed point `ν'` of `gamOp` with `∑_{p ∈ NN_0} ν(p) = 1/ν(east)`
  satisfies `T_ℓ ν' = ν' / ν(east)` for all `ℓ`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 MeasureTheory
open BipolarBusemann.Internal.Walk (Lstep)
open scoped ENNReal

/-! ### Words and concatenation -/

/-- The sequence `u ++ z`. -/
def appSeq (u : List Step) (z : ℕ → Step) : ℕ → Step := fun n =>
  if h : n < u.length then u[n] else z (n - u.length)

theorem measurable_appSeq (u : List Step) : Measurable (appSeq u) := by
  refine measurable_pi_iff.2 fun n => ?_
  unfold appSeq
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply _

theorem appSeq_append (u v : List Step) (z : ℕ → Step) :
    appSeq (u ++ v) z = appSeq u (appSeq v z) := by
  funext n
  unfold appSeq
  by_cases h1 : n < u.length
  · rw [dif_pos h1, dif_pos (by simp; omega), List.getElem_append_left h1]
  · by_cases h2 : n < u.length + v.length
    · rw [dif_neg h1, dif_pos (by simp; omega), dif_pos (by omega), List.getElem_append_right (by omega)]
    · rw [dif_neg h1, dif_neg (by simp; omega), dif_neg (by omega)]
      congr 1; simp; omega

/-- The level (first coordinate of the endpoint) of a word. -/
def levelOf (p : List Step) : ℤ := (partSum p p.length).1

/-- Nonnegative words ending at level `ℓ`. -/
def NNset (ℓ : ℕ) : Set (List Step) := {p | ZlNN p ∧ levelOf p = ℓ}

theorem partSum_cons_succ (s : Step) (w : List Step) (j : ℕ) :
    partSum (s :: w) (j + 1) = s.vec + partSum w j := by
  simp [partSum]

theorem partSum_append_left (p q : List Step) {j : ℕ} (h : j ≤ p.length) :
    partSum (p ++ q) j = partSum p j := by
  simp [partSum, List.take_append_of_le_length h]

theorem partSum_append_right (p q : List Step) (m : ℕ) :
    partSum (p ++ q) (p.length + m) = partSum p p.length + partSum q m := by
  unfold partSum
  rw [List.take_length_add_append, List.map_append, List.sum_append]
  simp

theorem levelOf_append_east (p q : List Step) :
    levelOf (p ++ Step.east :: q) = levelOf p + 1 + levelOf q := by
  unfold levelOf
  have h := partSum_append_right p (Step.east :: q) (q.length + 1)
  have e : (p ++ Step.east :: q).length = p.length + (q.length + 1) := by simp
  rw [e, h]
  have h2 : partSum (Step.east :: q) (q.length + 1) = Step.east.vec + partSum q q.length :=
    partSum_cons_succ _ _ _
  rw [h2]
  simp [Step.vec]
  omega

theorem append_east_mem (ℓ : ℕ) {p q : List Step} (hp : p ∈ NNset ℓ) (hq : q ∈ NNset 0) :
    p ++ Step.east :: q ∈ NNset (ℓ + 1) := by
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  refine ⟨fun j hj => ?_, ?_⟩
  · by_cases h : j ≤ p.length
    · rw [partSum_append_left _ _ h]; exact hp1 j h
    · obtain ⟨m, rfl⟩ : ∃ m, j = p.length + (m + 1) := ⟨j - p.length - 1, by omega⟩
      have hm : m ≤ q.length := by simp at hj; omega
      rw [partSum_append_right, partSum_cons_succ]
      have := hq1 m hm
      have h0 := hp2
      unfold levelOf at h0
      simp [Step.vec] at this ⊢
      omega
  · rw [levelOf_append_east, hp2, hq2]; simp

theorem append_east_inj {ℓ : ℕ} {p q p' q' : List Step} (hp : p ∈ NNset ℓ) (hq : q ∈ NNset 0)
    (hp' : p' ∈ NNset ℓ) (hq' : q' ∈ NNset 0) (h : p ++ Step.east :: q = p' ++ Step.east :: q') :
    p = p' ∧ q = q' := by
  have key : ∀ {p q p' q' : List Step}, p ∈ NNset ℓ → q ∈ NNset 0 → p' ∈ NNset ℓ →
      p ++ Step.east :: q = p' ++ Step.east :: q' → p.length < p'.length → False := by
    intro p q p' q' hp hq hp' h hlt
    obtain ⟨m, hm⟩ : ∃ m, p'.length = p.length + (m + 1) := ⟨p'.length - p.length - 1, by omega⟩
    have hmq : m ≤ q.length := by
      have := congrArg List.length h
      simp at this; have h3 := hp'.2; omega
    have e1 : partSum (p ++ Step.east :: q) p'.length = partSum p' p'.length := by
      rw [h, partSum_append_left _ _ le_rfl]
    have e2 : partSum (p ++ Step.east :: q) p'.length =
        partSum p p.length + (Step.east.vec + partSum q m) := by
      rw [hm, partSum_append_right, partSum_cons_succ]
    have h3 := hq.1 m hmq
    have h4 := hp.2
    have h5 := hp'.2
    unfold levelOf at h4 h5
    have := congrArg Prod.fst (e1.symm.trans e2)
    simp [Step.vec] at this h3
    omega
  rcases lt_trichotomy p.length p'.length with hlt | heq | hgt
  · exact (key hp hq hp' h hlt).elim
  · have := List.append_inj h heq
    exact ⟨this.1, by simpa using this.2⟩
  · exact (key hp' hq' hp h.symm hgt).elim

theorem append_east_surj {ℓ : ℕ} {r : List Step} (hr : r ∈ NNset (ℓ + 1)) :
    ∃ p q, p ∈ NNset ℓ ∧ q ∈ NNset 0 ∧ r = p ++ Step.east :: q := by
  classical
  obtain ⟨hr1, hr2⟩ := hr
  have hlen : 0 < r.length := by
    by_contra h0
    have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [levelOf, partSum] at hr2
    omega
  set S := (Finset.range r.length).filter fun j => (partSum r j).1 ≤ ℓ with hS
  have hne : S.Nonempty := ⟨0, by simp [hS, partSum, hlen]⟩
  set a := S.max' hne with ha
  have haS : a ∈ S := Finset.max'_mem _ _
  have ha1 : a < r.length ∧ (partSum r a).1 ≤ ℓ := by simpa [hS] using haS
  have hgt : ∀ j, a < j → j ≤ r.length → (ℓ : ℤ) + 1 ≤ (partSum r j).1 := by
    intro j hj hjr
    by_cases hjl : j = r.length
    · subst hjl; rw [show (partSum r r.length).1 = levelOf r from rfl, hr2]; simp
    · by_contra hcon
      have : j ∈ S := by simp [hS]; omega
      have := Finset.le_max' S j this
      omega
  have hstep : (partSum r (a + 1)).1 = (partSum r a).1 + (r[a]'ha1.1).vec.1 := by
    rw [zl_partSum_succ' (List.getElem?_eq_getElem ha1.1)]; rfl
  have hup := hgt (a + 1) (by omega) (by omega)
  have hle := zl_step_vec_fst_le (r[a]'ha1.1)
  have hv : (r[a]'ha1.1).vec.1 = 1 := by omega
  have hea : r[a]'ha1.1 = Step.east := zl_step_eq_east_of_fst hv
  have hlevel : (partSum r a).1 = ℓ := by omega
  have hdrop : r.drop a = Step.east :: r.drop (a + 1) := by
    rw [zl_drop_eq_cons (List.getElem?_eq_getElem ha1.1), hea]
  refine ⟨r.take a, r.drop (a + 1), ⟨fun j hj => ?_, ?_⟩, ⟨fun m hm => ?_, ?_⟩, ?_⟩
  · have hl : (r.take a).length = a := by simp; omega
    rw [hl] at hj
    rw [zl_partSum_take' r hj]; exact hr1 j (by omega)
  · have hl : (r.take a).length = a := by simp; omega
    simp only [levelOf, hl, zl_partSum_take' r le_rfl]; exact hlevel
  · have hl : (r.drop (a + 1)).length = r.length - (a + 1) := by simp
    have := zl_partSum_add' r (a + 1) m
    have h2 := hgt (a + 1 + m) (by omega) (by omega)
    have h3 := congrArg Prod.fst this
    simp only [Prod.fst_add] at h3
    omega
  · have hl : (r.drop (a + 1)).length = r.length - (a + 1) := by simp
    have := zl_partSum_add' r (a + 1) (r.drop (a + 1)).length
    rw [show a + 1 + (r.drop (a + 1)).length = r.length by omega] at this
    have h3 := congrArg Prod.fst this
    simp only [Prod.fst_add] at h3
    have h4 : (partSum r r.length).1 = (ℓ : ℤ) + 1 := hr2
    unfold levelOf
    omega
  · conv_lhs => rw [← List.take_append_drop a r, hdrop]


/-! ### The block operators -/

open Classical in
/-- `blockOp W ℓ M`: prepend a nonnegative word `p` ending at level `ℓ` (weighted by `ν(p)`) and an east step
to a sequence drawn from `M`. -/
def blockOp (W : Weights) (ℓ : ℕ) (M : Measure (ℕ → Step)) : Measure (ℕ → Step) :=
  Measure.sum fun p : List Step =>
    (if p ∈ NNset ℓ then zl_wprod W p else 0) • M.map (appSeq (p ++ [Step.east]))

open Classical in
theorem blockOp_apply (W : Weights) (ℓ : ℕ) (M : Measure (ℕ → Step)) {B : Set (ℕ → Step)}
    (hB : MeasurableSet B) :
    blockOp W ℓ M B = ∑' p : List Step,
      (if p ∈ NNset ℓ then zl_wprod W p else 0) * M (appSeq (p ++ [Step.east]) ⁻¹' B) := by
  unfold blockOp
  rw [Measure.sum_apply _ hB]
  refine tsum_congr fun p => ?_
  rw [Measure.smul_apply, Measure.map_apply (measurable_appSeq _) hB, smul_eq_mul]

theorem blockOp_smul (W : Weights) (ℓ : ℕ) (a : ℝ≥0∞) (M : Measure (ℕ → Step)) :
    blockOp W ℓ (a • M) = a • blockOp W ℓ M := by
  refine Measure.ext fun B hB => ?_
  rw [blockOp_apply W ℓ _ hB, Measure.smul_apply, blockOp_apply W ℓ _ hB, smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  ring

theorem blockOp_sum (W : Weights) (ℓ : ℕ) {ι : Type*} [Countable ι] (μ : ι → Measure (ℕ → Step)) :
    blockOp W ℓ (Measure.sum μ) = Measure.sum fun k => blockOp W ℓ (μ k) := by
  refine Measure.ext fun B hB => ?_
  rw [blockOp_apply W ℓ _ hB, Measure.sum_apply _ hB]
  simp_rw [blockOp_apply W ℓ _ hB]
  rw [tsum_comm]
  refine tsum_congr fun p => ?_
  rw [Measure.sum_apply _ (measurable_appSeq _ hB), ← ENNReal.tsum_mul_left]

open Classical in
theorem blockOp_univ (W : Weights) (ℓ : ℕ) (M : Measure (ℕ → Step)) :
    blockOp W ℓ M Set.univ = (∑' p : List Step, if p ∈ NNset ℓ then zl_wprod W p else 0) * M Set.univ := by
  rw [blockOp_apply W ℓ _ MeasurableSet.univ, ← ENNReal.tsum_mul_right]
  simp

/-- `T_{ℓ+1} = ν(east) · T_ℓ ∘ T_0` (last exit from levels `≤ ℓ`). -/
theorem blockOp_succ (W : Weights) (ℓ : ℕ) (M : Measure (ℕ → Step)) :
    blockOp W (ℓ + 1) M = W.nu {Step.east} • blockOp W ℓ (blockOp W 0 M) := by
  classical
  refine Measure.ext fun B hB => ?_
  rw [blockOp_apply W _ _ hB, Measure.smul_apply, blockOp_apply W ℓ _ hB, smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  -- the right side as a sum over pairs
  have hR : ∀ p : List Step,
      W.nu {Step.east} * ((if p ∈ NNset ℓ then zl_wprod W p else 0) *
        blockOp W 0 M (appSeq (p ++ [Step.east]) ⁻¹' B)) =
      ∑' q : List Step, if p ∈ NNset ℓ ∧ q ∈ NNset 0 then
        W.nu {Step.east} * zl_wprod W p * zl_wprod W q *
          M (appSeq ((p ++ Step.east :: q) ++ [Step.east]) ⁻¹' B) else 0 := by
    intro p
    by_cases hp : p ∈ NNset ℓ
    · rw [blockOp_apply W 0 _ (measurable_appSeq _ hB)]
      simp only [hp, ite_true, true_and]
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun q => ?_
      by_cases hq : q ∈ NNset 0
      · simp only [hq, ite_true]
        have : appSeq (q ++ [Step.east]) ⁻¹' (appSeq (p ++ [Step.east]) ⁻¹' B) =
            appSeq ((p ++ Step.east :: q) ++ [Step.east]) ⁻¹' B := by
          ext z
          simp only [Set.mem_preimage]
          rw [show (p ++ Step.east :: q) ++ [Step.east] = (p ++ [Step.east]) ++ (q ++ [Step.east]) by simp,
            appSeq_append (p ++ [Step.east]) (q ++ [Step.east])]
        rw [this]; ring
      · simp [hq]
    · simp [hp]
  simp_rw [hR]
  rw [← tsum_prod]
  -- reindex
  have hL : ∑' r : List Step, (if r ∈ NNset (ℓ + 1) then zl_wprod W r else 0) *
        M (appSeq (r ++ [Step.east]) ⁻¹' B) =
      ∑' r : List Step, if r ∈ NNset (ℓ + 1) then zl_wprod W r *
        M (appSeq (r ++ [Step.east]) ⁻¹' B) else 0 := by
    refine tsum_congr fun r => ?_
    split_ifs <;> simp
  rw [hL]
  set X : Set (List Step × List Step) := {x | x.1 ∈ NNset ℓ ∧ x.2 ∈ NNset 0} with hX
  set f : List Step → ℝ≥0∞ := fun r => if r ∈ NNset (ℓ + 1) then zl_wprod W r *
        M (appSeq (r ++ [Step.east]) ⁻¹' B) else 0 with hf
  let g : X → List Step := fun x => x.1.1 ++ Step.east :: x.1.2
  have hinj : Function.Injective g := by
    intro x y hxy
    obtain ⟨h1, h2⟩ := append_east_inj x.2.1 x.2.2 y.2.1 y.2.2 hxy
    exact Subtype.ext (Prod.ext h1 h2)
  have hsupp : Function.support f ⊆ Set.range g := by
    intro r hr
    have hr' : r ∈ NNset (ℓ + 1) := by
      by_contra h
      exact hr (by simp [hf, h])
    obtain ⟨p, q, hp, hq, rfl⟩ := append_east_surj hr'
    exact ⟨⟨(p, q), hp, hq⟩, rfl⟩
  rw [← hinj.tsum_eq hsupp]
  have e3 : ∑' x : List Step × List Step, (if x.1 ∈ NNset ℓ ∧ x.2 ∈ NNset 0 then
        W.nu {Step.east} * zl_wprod W x.1 * zl_wprod W x.2 *
          M (appSeq ((x.1 ++ Step.east :: x.2) ++ [Step.east]) ⁻¹' B) else 0) =
      ∑' x : X, W.nu {Step.east} * zl_wprod W x.1.1 * zl_wprod W x.1.2 *
          M (appSeq ((x.1.1 ++ Step.east :: x.1.2) ++ [Step.east]) ⁻¹' B) := by
    rw [tsum_subtype X (fun x : List Step × List Step => W.nu {Step.east} * zl_wprod W x.1 *
      zl_wprod W x.2 * M (appSeq ((x.1 ++ Step.east :: x.2) ++ [Step.east]) ⁻¹' B))]
    refine tsum_congr fun x => ?_
    simp [Set.indicator, hX]
  rw [e3]
  refine tsum_congr fun x => ?_
  have hm : g x ∈ NNset (ℓ + 1) := append_east_mem ℓ x.2.1 x.2.2
  simp only [hf, hm, if_true]
  show zl_wprod W (x.1.1 ++ Step.east :: x.1.2) * _ = _
  simp only [zl_wprod, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  ring


theorem blockOp_pow (W : Weights) (ℓ : ℕ) (M : Measure (ℕ → Step)) :
    blockOp W ℓ M = (W.nu {Step.east}) ^ ℓ • ((blockOp W 0)^[ℓ + 1] M) := by
  induction ℓ generalizing M with
  | zero => simp
  | succ ℓ ih =>
    have h : (blockOp W 0)^[ℓ + 1] (blockOp W 0 M) = (blockOp W 0)^[ℓ + 1 + 1] M :=
      (Function.iterate_succ_apply _ _ _).symm
    rw [blockOp_succ, ih (blockOp W 0 M), smul_smul, pow_succ', h]

theorem blockOp_comm (W : Weights) (ℓ : ℕ) (M : Measure (ℕ → Step)) :
    blockOp W ℓ (blockOp W 0 M) = blockOp W 0 (blockOp W ℓ M) := by
  rw [blockOp_pow W ℓ (blockOp W 0 M), blockOp_pow W ℓ M, blockOp_smul]
  congr 1
  exact (Function.iterate_succ_apply (blockOp W 0) (ℓ + 1) M).symm.trans
    (Function.iterate_succ_apply' (blockOp W 0) (ℓ + 1) M)

/-! ### The first-block operator and its uniqueness -/

open Classical in
/-- `gamOp W M`: prepend a nonnegative word `p` and an east step, weighted by `ν(p) · ν(L < -level p)`. -/
def gamOp (W : Weights) (M : Measure (ℕ → Step)) : Measure (ℕ → Step) :=
  Measure.sum fun p : List Step =>
    (if ZlNN p then zl_wprod W p * W.nu {s | Lstep s < -levelOf p} else 0) •
      M.map (appSeq (p ++ [Step.east]))

open Classical in
theorem gamOp_apply (W : Weights) (M : Measure (ℕ → Step)) {B : Set (ℕ → Step)} (hB : MeasurableSet B) :
    gamOp W M B = ∑' p : List Step, (if ZlNN p then zl_wprod W p * W.nu {s | Lstep s < -levelOf p} else 0) *
      M (appSeq (p ++ [Step.east]) ⁻¹' B) := by
  unfold gamOp
  rw [Measure.sum_apply _ hB]
  refine tsum_congr fun p => ?_
  rw [Measure.smul_apply, Measure.map_apply (measurable_appSeq _) hB, smul_eq_mul]

theorem zlNN_levelOf_nonneg {p : List Step} (h : ZlNN p) : 0 ≤ levelOf p := h p.length le_rfl

theorem gamOp_eq_sum (W : Weights) (M : Measure (ℕ → Step)) :
    gamOp W M = Measure.sum fun ℓ : ℕ => W.nu {s | Lstep s < -(ℓ : ℤ)} • blockOp W ℓ M := by
  classical
  refine Measure.ext fun B hB => ?_
  rw [gamOp_apply W M hB, Measure.sum_apply _ hB]
  simp_rw [Measure.smul_apply, smul_eq_mul, blockOp_apply W _ _ hB, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun p => ?_
  by_cases hp : ZlNN p
  · have hl : ((levelOf p).toNat : ℤ) = levelOf p := Int.toNat_of_nonneg (zlNN_levelOf_nonneg hp)
    rw [tsum_eq_single (levelOf p).toNat]
    · have : p ∈ NNset (levelOf p).toNat := ⟨hp, hl.symm⟩
      simp only [this, if_true, hp, hl]
      ring
    · intro ℓ hℓ
      have : p ∉ NNset ℓ := fun h => hℓ (by have := h.2; omega)
      simp [this]
  · have hn : ∀ ℓ : ℕ, p ∉ NNset ℓ := fun ℓ h => hp h.1
    simp [hp, hn]


open Classical in
theorem appSeq_preimage_cyl (u w : List Step) :
    appSeq u ⁻¹' zl_cylL w =
      if (∀ i (hi : i < w.length) (hiu : i < u.length), w[i] = u[i]) then
        zl_cylL (w.drop u.length) else ∅ := by
  split_ifs with hc
  · ext z
    simp only [Set.mem_preimage, zl_cylL, Set.mem_setOf_eq, List.length_drop]
    constructor
    · intro h m hm
      have := h (u.length + m) (by omega)
      simp only [appSeq, dif_neg (show ¬ (u.length + m < u.length) by omega),
        Nat.add_sub_cancel_left] at this
      rw [this, List.getElem_drop]
    · intro h i hi
      by_cases hiu : i < u.length
      · simp only [appSeq, dif_pos hiu]; exact (hc i hi hiu).symm
      · simp only [appSeq, dif_neg hiu]
        have := h (i - u.length) (by omega)
        rw [this, List.getElem_drop]
        congr 1; omega
  · push Not at hc
    obtain ⟨i, hi, hiu, hne⟩ := hc
    ext z
    simp only [Set.mem_preimage, zl_cylL, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have := h i hi
    simp only [appSeq, dif_pos hiu] at this
    exact hne this.symm

open Classical in
theorem gamOp_apply_cyl (W : Weights) (M : Measure (ℕ → Step)) (w : List Step) :
    gamOp W M (zl_cylL w) = ∑' p : List Step,
      (if ZlNN p then zl_wprod W p * W.nu {s | Lstep s < -levelOf p} else 0) *
      M (if (∀ i (hi : i < w.length) (hiu : i < (p ++ [Step.east]).length),
          w[i] = (p ++ [Step.east])[i]) then zl_cylL (w.drop (p ++ [Step.east]).length) else ∅) := by
  rw [gamOp_apply W M (zl_measurableSet_cylL w)]
  refine tsum_congr fun p => ?_
  rw [appSeq_preimage_cyl]

theorem zl_cylL_nil : zl_cylL [] = Set.univ := by
  ext z; simp [zl_cylL]

/-- Uniqueness of the fixed point of `gamOp` on cylinders, given equal total mass. -/
theorem gam_unique (W : Weights) {X Y : Measure (ℕ → Step)} (hX : gamOp W X = X)
    (hY : gamOp W Y = Y) (hu : X Set.univ = Y Set.univ) :
    ∀ w : List Step, X (zl_cylL w) = Y (zl_cylL w) := by
  classical
  intro w
  induction' hn : w.length using Nat.strong_induction_on with n ih generalizing w
  by_cases h0 : w.length = 0
  · have : w = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    rw [zl_cylL_nil]; exact hu
  · conv_lhs => rw [← hX]
    conv_rhs => rw [← hY]
    rw [gamOp_apply_cyl, gamOp_apply_cyl]
    refine tsum_congr fun p => ?_
    congr 1
    split_ifs with hc
    · have hlt : (w.drop (p ++ [Step.east]).length).length < n := by
        simp only [List.length_drop, List.length_append, List.length_singleton]; omega
      exact ih _ hlt _ rfl
    · simp

theorem ext_of_zl_cyl {μ ν : Measure (ℕ → Step)} [IsFiniteMeasure μ]
    (h : ∀ w : List Step, μ (zl_cylL w) = ν (zl_cylL w)) (hu : μ Set.univ = ν Set.univ) : μ = ν := by
  haveI : Nonempty Step := ⟨Step.east⟩
  refine BipolarBusemann.Infrastructure.Walk.CondWalk.ext_of_cyl_finite (fun n u => ?_) hu
  rw [BipolarBusemann.Internal.Walk.cyl_eq_set]
  exact h _


theorem smul_measure_sum {α ι : Type*} [MeasurableSpace α] [Countable ι] (c : ℝ≥0∞)
    (μ : ι → Measure α) : c • Measure.sum μ = Measure.sum fun k => c • μ k := by
  refine Measure.ext fun B hB => ?_
  rw [Measure.smul_apply, Measure.sum_apply _ hB, Measure.sum_apply _ hB, smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  simp

theorem gamOp_hat_fixed (W : Weights) {ν' : Measure (ℕ → Step)} (hfix : gamOp W ν' = ν') :
    gamOp W (W.nu {Step.east} • blockOp W 0 ν') = W.nu {Step.east} • blockOp W 0 ν' := by
  have h1 : gamOp W (W.nu {Step.east} • blockOp W 0 ν') =
      Measure.sum fun ℓ : ℕ => W.nu {s | Lstep s < -(ℓ : ℤ)} •
        (W.nu {Step.east} • blockOp W 0 (blockOp W ℓ ν')) := by
    rw [gamOp_eq_sum]
    congr 1
    funext ℓ
    rw [blockOp_smul, blockOp_comm]
  have h2 : W.nu {Step.east} • blockOp W 0 (gamOp W ν') =
      Measure.sum fun ℓ : ℕ => W.nu {s | Lstep s < -(ℓ : ℤ)} •
        (W.nu {Step.east} • blockOp W 0 (blockOp W ℓ ν')) := by
    rw [gamOp_eq_sum, blockOp_sum, smul_measure_sum]
    congr 1
    funext ℓ
    rw [blockOp_smul, smul_comm]
  rw [h1, ← h2, hfix]

theorem blockOp_iter_eq (W : Weights) {ν' : Measure (ℕ → Step)}
    (h : blockOp W 0 ν' = (W.nu {Step.east})⁻¹ • ν') (n : ℕ) :
    (blockOp W 0)^[n] ν' = ((W.nu {Step.east})⁻¹) ^ n • ν' := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, blockOp_smul, h, smul_smul, pow_succ]

open Classical in
/-- **Key identity.**  If `ν'` is a probability fixed point of `gamOp` and `Σ_{p ∈ NN_0} ν(p) = 1/ν(east)`,
then `T_ℓ ν' = ν' / ν(east)` for every level `ℓ`. -/
theorem blockOp_eq_of_fixed (W : Weights) {ν' : Measure (ℕ → Step)} [IsProbabilityMeasure ν']
    (hfix : gamOp W ν' = ν')
    (hS : (∑' p : List Step, if p ∈ NNset 0 then zl_wprod W p else 0) * W.nu {Step.east} = 1)
    (ℓ : ℕ) : blockOp W ℓ ν' = (W.nu {Step.east})⁻¹ • ν' := by
  classical
  set c := W.nu {Step.east} with hc
  have hc0 : c ≠ 0 := by
    intro h; rw [h, mul_zero] at hS; exact zero_ne_one hS
  have hct : c ≠ ⊤ := by
    intro h
    rw [h] at hS
    have : (∑' p : List Step, if p ∈ NNset 0 then zl_wprod W p else 0) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hS; exact zero_ne_one hS
    rw [ENNReal.mul_top this] at hS
    exact ENNReal.top_ne_one hS
  have hmass : (c • blockOp W 0 ν') Set.univ = ν' Set.univ := by
    rw [Measure.smul_apply, blockOp_univ, smul_eq_mul, measure_univ, mul_one, mul_comm]
    exact hS
  have hu := gam_unique W hfix (gamOp_hat_fixed W hfix) hmass.symm
  have heq : ν' = c • blockOp W 0 ν' := ext_of_zl_cyl hu hmass.symm
  have h0 : blockOp W 0 ν' = c⁻¹ • ν' := by
    conv_rhs => rw [heq]
    rw [smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul]
  have hsc : c ^ ℓ * c⁻¹ ^ (ℓ + 1) = c⁻¹ := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel hc0 hct, one_pow, one_mul]
  rw [blockOp_pow, blockOp_iter_eq W h0, smul_smul, hsc]

end BipolarUniversality.FuncEq
end
