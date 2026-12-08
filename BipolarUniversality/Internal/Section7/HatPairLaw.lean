module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatPairCone
public import BipolarBusemann.Internal.Walk.Lemmas
public import BipolarBusemann.Internal.Walk.QuadrantLaw
public import BipolarBusemann.Infrastructure.Walk.CondWalk.Regeneration
public import BipolarBusemann.Internal.Quadrant.BeadLaw
public import BipolarBusemann.Internal.Quadrant.StructureWalk
public import BipolarUniversality.Internal.Sec7Base.Def72Total
public import BipolarUniversality.Frozen.Defs.uTiltedLaw

/-!
# Section 7: Lemma 7.4, the law (7.7) of the hat pair `(M̂(r), ẑ(r))`

`paper.txt:L4880-4895`.  `lemma_7_4_law`: for every `μ` with `IsQuadrantLaw W 0 μ` (satisfied by the conditioned
walk, `isQuadrantLaw_Phat`, and unique, `exists_unique_quadrantLaw`) and `r ≥ 1`,
`μ {ζ | HatPairIs r ζ p} = uTiltedLaw W r {p}` for every marked class `p`, and `μ`-almost surely some `p`
satisfies `HatPairIs r ζ p`.

Route.  `μ = P̂_0` (uniqueness of the quadrant law).  For `p = (n, ℓ, c, j)` the event `HatPairIs r ζ p` is, almost
surely, `hatSet r hr p` (`hatPairIs_iff`): the cylinder of the cone word of `c` followed by an east step
(`τ̂ = n`, `M̂ = c` by the sealed Lemma 2.18 cylinder identification) intersected with
`{min_{i ≥ n} L̂(i) = ℓ - j}` (`ẑ` has index `ℓ̂ = min`, `zHatIdx_eq`).  The cylinder has mass
`U(ℓ) c^n ∏ ω^f` by the h-transform formula `IsQuadrantLaw`; the Markov property of `P̂` at time `n`
(`Phat_cyl_inter_shift`) and BGW26a Lemma 3.10 (`Phat_forever_ge_frozen`) give the conditional probability
`(U(j) - U(j-1)) / U(ℓ)` of the minimum event, so `μ (hatSet p) = uTiltedMass W p` (`mu_hatSet`).  The sets
`hatSet p` are disjoint (`hatSet_unique`) and almost surely cover (`exists_hatSet_of_good`), so the total mass
`C_r` equals `1` and `uTiltedLaw W r {p} = uTiltedMass W p`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Cor26 BipolarBusemann.Lemma218 BipolarBusemann.Internal.LocalLimit
  MeasureTheory
open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Internal.Quadrant
open scoped ENNReal NNReal

theorem quadLaw_isProb (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    IsProbabilityMeasure μ := by
  refine ⟨?_⟩
  have h := hμ []
  have hu : {ζ : ℕ → Step | ∀ i (h : i < ([] : List Step).length), ζ i = ([] : List Step)[i]} = Set.univ := by
    ext ζ; simp
  rw [hu] at h
  rw [h]
  simp [partSum, U_zero_eq_one]

theorem quadLaw_eq_Phat (W : Weights) {μ : Measure (ℕ → Step)} (hμ : IsQuadrantLaw W 0 μ) :
    μ = CondWalk.Phat W.nu Internal.Walk.Lstep 0 := by
  have := quadLaw_isProb W hμ
  obtain ⟨ν, hν, huniq⟩ := Internal.Walk.existsUnique_isQuadrantLaw W 0
  exact (huniq μ ⟨inferInstance, hμ⟩).trans (huniq _ ⟨inferInstance, Internal.Walk.isQuadrantLaw_Phat W 0⟩).symm


open Internal.Walk (Lstep Lsum_Lstep Phat_forever_ge_frozen)

/-- Relative event "`min_i L̂'(i) = -j`" for a walk started at level `ℓ`. -/
def hatBset (j : ℕ) : Set (ℕ → Step) :=
  {ω | (∀ i, -(j : ℤ) ≤ CondWalk.Lsum Lstep i ω) ∧ ∃ i, CondWalk.Lsum Lstep i ω = -(j : ℤ)}

/-- `A'_s`: the walk never goes below `-s`. -/
def Aset' (s : ℕ) : Set (ℕ → Step) := {ω | ∀ i, -(s : ℤ) ≤ CondWalk.Lsum Lstep i ω}

theorem measurableSet_Aset' (s : ℕ) : MeasurableSet (Aset' s) := by
  have := CondWalk.measurableSet_forall_le (α := Step) Lstep (-(s : ℤ)) 0
  simpa [Aset'] using this

theorem Aset'_mono {s t : ℕ} (h : s ≤ t) : Aset' s ⊆ Aset' t := fun ω hω i => by
  have := hω i; have : (s : ℤ) ≤ t := by exact_mod_cast h
  omega

theorem Bset_eq_diff (j : ℕ) (hj : 1 ≤ j) : hatBset j = Aset' j \ Aset' (j - 1) := by
  ext ω
  simp only [hatBset, Aset', Set.mem_sdiff, Set.mem_ofPred_eq, not_forall, not_le]
  constructor
  · rintro ⟨h1, i, hi⟩
    refine ⟨h1, i, ?_⟩
    have : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
    omega
  · rintro ⟨h1, i, hi⟩
    refine ⟨h1, i, ?_⟩
    have : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
    have := h1 i
    omega

theorem Bset_zero : hatBset 0 = Aset' 0 := by
  ext ω
  simp only [hatBset, Aset', Set.mem_ofPred_eq]
  refine ⟨fun h => h.1, fun h => ⟨h, 0, by simp [CondWalk.Lsum]⟩⟩

theorem Phat_Aset' (W : Weights) {ℓ s : ℕ} (hs : s ≤ ℓ) :
    CondWalk.Phat W.nu Lstep ℓ (Aset' s) = W.U (s : ℝ≥0) / W.U (ℓ : ℝ≥0) := by
  rw [← Phat_forever_ge_frozen W hs]
  congr 1
  ext ω
  simp only [Aset', Set.mem_ofPred_eq, Lsum_Lstep]
  refine forall_congr' fun i => ?_
  omega

theorem Phat_Bset (W : Weights) {ℓ j : ℕ} (hj : j ≤ ℓ) :
    CondWalk.Phat W.nu Lstep ℓ (hatBset j) = uJump W j / W.U (ℓ : ℝ≥0) := by
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    rw [Bset_zero, Phat_Aset' W hj]
    simp [uJump]
  · rw [Bset_eq_diff j hpos, MeasureTheory.measure_sdiff (Aset'_mono (Nat.sub_le j 1))
      (measurableSet_Aset' _).nullMeasurableSet (measure_ne_top _ _), Phat_Aset' W hj,
      Phat_Aset' W (by omega)]
    have hne : W.U (ℓ : ℝ≥0) ≠ 0 := (zero_lt_one.trans_le (Sec7Base.one_le_U_nat W ℓ)).ne'
    rw [← ENNReal.sub_div (fun _ _ => hne)]
    simp [uJump, hpos.ne']


theorem measurableSet_hatBset (j : ℕ) : MeasurableSet (hatBset j) := by
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0; rw [Bset_zero]; exact measurableSet_Aset' 0
  · rw [Bset_eq_diff j hpos]
    exact (measurableSet_Aset' j).diff (measurableSet_Aset' _)

theorem minEv_iff_shift {ζ : ℕ → Step} {n ℓ j : ℕ} (hj : j ≤ ℓ) (hL : CondWalk.Lsum Lstep n ζ = ℓ) :
    ζ ∈ minEv n (ℓ - j) ↔ shiftN n ζ ∈ hatBset j := by
  have key : ∀ t, (ZwalkN ζ (n + t)).1 = ℓ + CondWalk.Lsum Lstep t (shiftN n ζ) := by
    intro t
    rw [← Lsum_Lstep, CondWalk.Lsum_add_shift, hL]
  have hc : ((ℓ - j : ℕ) : ℤ) = (ℓ : ℤ) - j := by omega
  constructor
  · rintro ⟨h1, i, hi, hv⟩
    refine ⟨fun t => ?_, i - n, ?_⟩
    · have := h1 (n + t) (by omega)
      rw [key] at this
      omega
    · have := key (i - n)
      rw [show n + (i - n) = i by omega] at this
      omega
  · rintro ⟨h1, t, ht⟩
    refine ⟨fun i hi => ?_, n + t, by omega, ?_⟩
    · obtain ⟨t', rfl⟩ : ∃ t', i = n + t' := ⟨i - n, by omega⟩
      rw [key]
      have := h1 t'
      omega
    · rw [key]; omega

theorem exists_mem_fixedCyl (u : List Step) : (fun i => u.getD i Step.east) ∈ fixedCyl u := by
  rw [mem_fixedCyl_iff]
  intro i h
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem fixedCyl_eq_cyl (u : List Step) :
    fixedCyl u = CondWalk.cyl u.length (fun i => u.getD i Step.east) := by
  ext ζ
  rw [mem_fixedCyl_iff]
  simp only [CondWalk.cyl, Set.mem_ofPred_eq]
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · rw [h i hi]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · rw [h i hi]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem partSum_eq_ZwalkN {u : List Step} {ζ : ℕ → Step} (hζ : ζ ∈ fixedCyl u) {j : ℕ}
    (hj : j ≤ u.length) : partSum u j = ZwalkN ζ j := by
  have : (List.range u.length).map ζ = u := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    rw [mem_fixedCyl_iff] at hζ
    simpa using hζ i (by simpa using h2)
  rw [← partSum_range ζ u.length j hj, this]


theorem lawZ_coneWord (W : Weights) (r : ℕ) (hr : 1 ≤ r) {n ℓ : ℕ} (c : Mnlr n ℓ r) :
    ((coneWord r hr c).map W.nuMass).prod = W.c ^ n * (weight W.ω c : ℝ≥0∞) := by
  rw [← lawZ_cyl, coneWord, ← eventR_inter_eq_cyl r hr c, lawZ_eventR_inter W r hr c]

theorem mu_hatSet (W : Weights) (r : ℕ) (hr : 1 ≤ r) {μ : Measure (ℕ → Step)}
    (hμ : IsQuadrantLaw W 0 μ) {n ℓ : ℕ} (c : Mnlr n ℓ r) (j : Fin (ℓ + 1)) :
    μ (hatSet r hr ⟨n, ℓ, c, j⟩) = uTiltedMass W ⟨n, ℓ, c, j⟩ := by
  have hμP := quadLaw_eq_Phat W hμ
  have hjℓ : (j : ℕ) ≤ ℓ := Nat.lt_succ_iff.mp j.2
  set u := coneWord r hr c with hu
  have hlen : u.length = n := length_coneWord r hr c
  set u' : ℕ → Step := fun i => u.getD i Step.east with hu'
  have hζ0 : u' ∈ fixedCyl u := exists_mem_fixedCyl u
  obtain ⟨hend, -, hLnn, -⟩ := coneWord_facts r hr c hζ0
  have hLsum : CondWalk.Lsum Lstep n u' = ℓ := by
    rw [Lsum_Lstep, hend]
  have hcyl : fixedCyl u = CondWalk.cyl n u' := by rw [fixedCyl_eq_cyl, hlen]
  have hset : hatSet r hr ⟨n, ℓ, c, j⟩ = CondWalk.cyl n u' ∩ shiftN n ⁻¹' hatBset j := by
    unfold hatSet
    simp only
    rw [← hu, hcyl]
    ext ζ
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    refine and_congr_right fun hζ => ?_
    have hLζ : CondWalk.Lsum Lstep n ζ = ℓ := by
      rw [← hLsum]
      exact CondWalk.Lsum_congr le_rfl (fun i hi => hζ i hi)
    exact minEv_iff_shift hjℓ hLζ
  have hcylmeas := CondWalk.measurableSet_cyl (α := Step) n u'
  -- the cylinder mass
  have hq := hμ u
  have hq' : μ (fixedCyl u) = (W.c ^ n * (weight W.ω c : ℝ≥0∞)) * W.U (ℓ : ℝ≥0) := by
    have hfx : fixedCyl u = {ζ : ℕ → Step | ∀ i (h : i < u.length), ζ i = u[i]} := by
      ext ζ; rw [mem_fixedCyl_iff]; rfl
    rw [hfx, hq]
    have hcond : ∀ jj ≤ u.length, 0 ≤ ((0 : ℕ) : ℤ) + (partSum u jj).1 := by
      intro jj hjj
      rw [partSum_eq_ZwalkN hζ0 hjj]
      have := hLnn jj (by omega)
      simpa using this
    rw [if_pos hcond, partSum_eq_ZwalkN hζ0 le_rfl, hlen, hend]
    simp only [Nat.cast_zero, zero_add, U_zero_eq_one, div_one]
    have : (u.map fun s => W.nu {s}).prod = (u.map W.nuMass).prod := by
      congr 1
      exact List.map_congr_left fun s _ => Internal.Walk.nu_singleton W s
    rw [this, hu, lawZ_coneWord W r hr c]
    simp
  rw [hset, hμP]
  rw [CondWalk.Phat_cyl_inter_shift 0 n u' (measurableSet_hatBset j)]
  rw [hμP, hcyl] at hq'
  rw [hq']
  have hLs : ((((0 : ℕ) : ℤ) + CondWalk.Lsum Lstep n u').toNat) = ℓ := by
    rw [hLsum]; simp
  rw [hLs, Phat_Bset W hjℓ]
  have hne : W.U (ℓ : ℝ≥0) ≠ 0 := (zero_lt_one.trans_le (Sec7Base.one_le_U_nat W ℓ)).ne'
  have htop : W.U (ℓ : ℝ≥0) ≠ ⊤ := Sec7Base.U_nat_ne_top W ℓ
  unfold uTiltedMass
  have hUU : W.U (ℓ : ℝ≥0) * (W.U (ℓ : ℝ≥0))⁻¹ = 1 := ENNReal.mul_inv_cancel hne htop
  rw [div_eq_mul_inv]
  calc W.c ^ n * (weight W.ω c : ℝ≥0∞) * W.U (ℓ : ℝ≥0) * (uJump W j * (W.U (ℓ : ℝ≥0))⁻¹)
      = uJump W j * W.c ^ n * (weight W.ω c : ℝ≥0∞) * (W.U (ℓ : ℝ≥0) * (W.U (ℓ : ℝ≥0))⁻¹) := by ring
    _ = _ := by rw [hUU, mul_one]


theorem measurableSet_minEv (n s : ℕ) : MeasurableSet (minEv n s) := by
  have hm : ∀ i, Measurable fun ζ : ℕ → Step => (ZwalkN ζ i).1 :=
    fun i => (measurable_ZwalkN' i).fst
  have : minEv n s = (⋂ i, ⋂ (_ : n ≤ i), {ζ : ℕ → Step | (s : ℤ) ≤ (ZwalkN ζ i).1}) ∩
      (⋃ i, ⋃ (_ : n ≤ i), {ζ : ℕ → Step | (ZwalkN ζ i).1 = s}) := by
    ext ζ; simp [minEv]
  rw [this]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_)
    (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => ?_)
  · exact measurableSet_le measurable_const (hm i)
  · exact measurableSet_eq_fun (hm i) measurable_const

theorem measurableSet_hatSet (r : ℕ) (hr : 1 ≤ r) (p : MRightMarked r) :
    MeasurableSet (hatSet r hr p) := by
  unfold hatSet
  rw [fixedCyl_eq_cyl]
  exact (CondWalk.measurableSet_cyl _ _).inter (measurableSet_minEv _ _)

theorem hatSet_unique (r : ℕ) (hr : 1 ≤ r) {p p' : MRightMarked r} {ζ : ℕ → Step}
    (h : ζ ∈ hatSet r hr p) (h' : ζ ∈ hatSet r hr p') : p = p' := by
  obtain ⟨n, ℓ, c, j⟩ := p
  obtain ⟨n', ℓ', c', j'⟩ := p'
  obtain ⟨hc, hmin⟩ := h
  obtain ⟨hc', hmin'⟩ := h'
  simp only at hc hmin hc' hmin'
  obtain ⟨hz, -, -, htau⟩ := coneWord_facts r hr c hc
  obtain ⟨hz', -, -, htau'⟩ := coneWord_facts r hr c' hc'
  have hnn : n = n' := by
    rw [htau] at htau'; exact_mod_cast htau'
  subst hnn
  have hℓℓ : ℓ = ℓ' := by
    have := hz.symm.trans hz'
    have := congrArg Prod.fst this
    simpa using this
  subst hℓℓ
  have hlist : coneWord r hr c = coneWord r hr c' := by
    have e1 : (List.range n).map ζ = coneWord r hr c := by
      apply List.ext_getElem (by simp [length_coneWord])
      intro i h1 h2
      rw [mem_fixedCyl_iff] at hc
      simpa using hc i (by simpa using h2)
    have e2 : (List.range n).map ζ = coneWord r hr c' := by
      apply List.ext_getElem (by simp [length_coneWord])
      intro i h1 h2
      rw [mem_fixedCyl_iff] at hc'
      simpa using hc' i (by simpa using h2)
    rw [← e1, e2]
  have hcc : c = c' := by
    unfold coneWord at hlist
    have := List.append_cancel_right hlist
    have h2 := Subtype.ext this
    exact (coneEquiv (rep_pos c).2 hr).symm.injective h2
  subst hcc
  have hjj : (j : ℕ) = j' := by
    obtain ⟨h1, i, hi, hiv⟩ := hmin
    obtain ⟨h1', i', hi', hiv'⟩ := hmin'
    have a1 := h1' i hi
    have a2 := h1 i' hi'
    have hj1 := j.2
    have hj2 := j'.2
    omega
  have : j = j' := Fin.ext hjj
  subst this
  rfl


/-- For a good quadrant walk, `R̂` hits every level `-r`. -/
theorem exists_hit_of_good {ζ : ℕ → Step} (hg : Internal.Section4.QbGood ζ) (r : ℕ) (hr : 1 ≤ r) :
    ∃ n, (ZwalkN ζ n).2 = -(r : ℤ) := by
  have hcut : ∀ m, (ZwalkN ζ (Internal.Quadrant.qCutTime ζ (m + 1 + 1))).2 ≤
      (ZwalkN ζ (Internal.Quadrant.qCutTime ζ (m + 1))).2 - 1 := by
    intro m
    have hA := (hg.2.2 (m + 1)).2.1
    exact hA _ (hg.2.1 (by omega))
  have hdec : ∀ m, (ZwalkN ζ (Internal.Quadrant.qCutTime ζ (m + 1))).2 ≤
      (ZwalkN ζ (Internal.Quadrant.qCutTime ζ 1)).2 - m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => have := hcut m; omega
  have hex : ∃ n, (ZwalkN ζ n).2 ≤ -(r : ℤ) := by
    refine ⟨Internal.Quadrant.qCutTime ζ (((ZwalkN ζ (Internal.Quadrant.qCutTime ζ 1)).2 + r).toNat + 1), ?_⟩
    have := hdec (((ZwalkN ζ (Internal.Quadrant.qCutTime ζ 1)).2 + r).toNat)
    omega
  classical
  obtain ⟨n0, h0, hmin⟩ : ∃ n0, (ZwalkN ζ n0).2 ≤ -(r : ℤ) ∧
      ∀ m < n0, ¬ (ZwalkN ζ m).2 ≤ -(r : ℤ) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  rcases Nat.eq_zero_or_pos n0 with hz | hpos
  · exfalso
    subst hz
    rw [ZwalkN_zero' ζ] at h0
    simp only at h0
    omega
  · refine ⟨n0, ?_⟩
    have h1 := hmin (n0 - 1) (by omega)
    have h2 := R_succ_ge ζ (n0 - 1)
    rw [show n0 - 1 + 1 = n0 by omega] at h2
    omega


theorem exists_hatSet_of_good (r : ℕ) (hr : 1 ≤ r) {ζ : ℕ → Step}
    (hg : Internal.Section4.QbGood ζ) : ∃ p : MRightMarked r, ζ ∈ hatSet r hr p := by
  have hL := hg.1
  have hex := exists_hit_of_good hg r hr
  classical
  obtain ⟨n0, hR0, hmin0⟩ : ∃ n0, (ZwalkN ζ n0).2 = -(r : ℤ) ∧ ∀ m < n0, (ZwalkN ζ m).2 ≠ -(r : ℤ) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hn0pos : 1 ≤ n0 := by
    rcases Nat.eq_zero_or_pos n0 with hz | hpos
    · subst hz
      rw [ZwalkN_zero' ζ] at hR0
      simp only at hR0
      omega
    · exact hpos
  have hτ : hatTauR r ζ = (n0 : ℕ∞) :=
    (hatTauR_eq_coe_iff r hr ζ n0).2 ⟨hn0pos, hR0, fun m _ h2 => hmin0 m h2⟩
  have hE := hatExt_mem_eventR r hL
  have htauξ : tauR r (hatExt ζ) = (n0 : ℕ∞) := by rw [tauR_hatExt r hr, hτ]
  obtain ⟨hk1, ℓ', hℓ', hcone, heast⟩ := cone_of_tauR r hr hE htauξ
  let w : ConeWalk n0 ℓ' r := ⟨walkPrefix (hatExt ζ) (n0 - 1), hcone⟩
  let c : Mnlr n0 ℓ' r := coneEquiv (by omega) hr w
  have hsymm : (coneEquiv (rep_pos c).2 hr).symm c = w :=
    (coneEquiv (by omega) hr).symm_apply_apply w
  have hcyl : ζ ∈ fixedCyl (coneWord r hr c) := by
    rw [← hatExt_mem_cyl_iff, coneWord, hsymm, mem_cyl_append]
    refine ⟨?_, ?_⟩
    · show walkPrefix (hatExt ζ) (walkPrefix (hatExt ζ) (n0 - 1)).length = _
      rw [length_walkPrefix]
    · have : ((walkPrefix (hatExt ζ) (n0 - 1)).length : ℤ) + 1 = (n0 : ℤ) := by
        rw [length_walkPrefix]; omega
      show hatExt ζ (((walkPrefix (hatExt ζ) (n0 - 1)).length : ℕ) + 1 : ℤ) = _
      rw [this]; exact heast
  obtain ⟨hz, -, -, -⟩ := coneWord_facts r hr c hcyl
  obtain ⟨n1, hn1, hmin⟩ := exists_min_after hL n0
  have hLn0 : (ZwalkN ζ n0).1 = ℓ' := by rw [hz]
  have hmn := hmin n0 le_rfl
  have hn1nn := hL n1
  refine ⟨⟨n0, ℓ', c, ⟨ℓ' - ((ZwalkN ζ n1).1).toNat, by omega⟩⟩, hcyl, ?_, n1, hn1, ?_⟩
  · intro i hi
    have := hmin i hi
    simp only
    omega
  · simp only
    omega


theorem uTiltedLaw_singleton (W : Weights) (r : ℕ) (p : MRightMarked r) :
    uTiltedLaw W r {p} = (uTiltedTotal W r)⁻¹ * uTiltedMass W p := by
  have hp : MeasurableSet ({p} : Set (MRightMarked r)) := MeasurableSpace.measurableSet_top
  unfold uTiltedLaw
  rw [Measure.smul_apply, Measure.sum_apply _ hp]
  simp only [Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [tsum_eq_single p]
  · simp
  · intro q hq
    rw [Measure.dirac_apply' _ hp]
    simp [hq]

/-- **Lemma 7.4, the law (7.7) of the hat pair.** -/
theorem lemma_7_4_law (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    (r : ℕ) (hr : 1 ≤ r) :
    (∀ p : MRightMarked r, μ {ζ | HatPairIs r ζ p} = uTiltedLaw W r {p}) ∧
    μ {ζ | ∀ p : MRightMarked r, ¬ HatPairIs r ζ p} = 0 := by
  have hae := Internal.Section4.ae_qbGood W hμ
  have hiff : ∀ p : MRightMarked r, {ζ | HatPairIs r ζ p} =ᵐ[μ] hatSet r hr p := fun p =>
    Filter.eventuallyEqSet_iff.2 (hae.mono fun ζ hg => hatPairIs_iff r hr hg p)
  have := quadLaw_isProb W hμ
  have hcount : Countable (MRightMarked r) := by
    unfold MRightMarked; infer_instance
  -- total mass `1`
  have hdisj : Pairwise (Function.onFun Disjoint (hatSet r hr)) := fun p p' hpp' =>
    Set.disjoint_left.2 fun ζ h h' => hpp' (hatSet_unique r hr h h')
  have hUnion : μ (⋃ p, hatSet r hr p) = 1 := by
    have : (⋃ p, hatSet r hr p) =ᵐ[μ] (Set.univ : Set (ℕ → Step)) :=
      Filter.eventuallyEqSet_iff.2 (hae.mono fun ζ hg => by
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        exact exists_hatSet_of_good r hr hg)
    rw [measure_congr this]; simp
  have hsum : ∑' p : MRightMarked r, uTiltedMass W p = 1 := by
    rw [← hUnion, measure_iUnion hdisj (measurableSet_hatSet r hr)]
    exact tsum_congr fun p => (mu_hatSet W r hr hμ p.2.2.1 p.2.2.2).symm
  have htot : uTiltedTotal W r = 1 := hsum
  refine ⟨fun p => ?_, ?_⟩
  · rw [measure_congr (hiff p), uTiltedLaw_singleton, htot, inv_one, one_mul]
    exact mu_hatSet W r hr hμ p.2.2.1 p.2.2.2
  · have : ∀ᵐ ζ ∂μ, ∃ p : MRightMarked r, HatPairIs r ζ p := hae.mono fun ζ hg => by
      obtain ⟨p, hp⟩ := exists_hatSet_of_good r hr hg
      exact ⟨p, (hatPairIs_iff r hr hg p).2 hp⟩
    have h2 := ae_iff.1 this
    simpa using h2

end BipolarUniversality.Section7

end
