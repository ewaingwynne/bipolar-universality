/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.WalkBlocks
public import BipolarUniversality.Internal.FuncEq.Prop45

/-!
# `E^k_{ij}` is independent of `Ẑ` (packet P6b, walk level)

`Ẑ = p ++ [east] ++ Ẑ'`, where `(p, s)` is the first piece of the walk (`Adm`: a nonnegative word `p` followed by a
jump `s` below `0`) and `Ẑ' = Ẑ(shiftN N^R_1 ·)` is independent of it (strong Markov at `N^R_1`, `lawN_block`).

* `gamOp_zhatLaw`: the law of `Ẑ` is a fixed point of the first-piece operator `gamOp` of `WalkBlocks.lean`.
* `sum_NNset_zero`: `∑_{p ∈ NN_0} ν(p) = 1/ν(east)` (from Prop 4.5, `lawN_EsetN`, and `exists_face_pos`).
* `lawN_EsetN_inter`: `P(E^k_{ij} ∩ {Ẑ ∈ B}) = ν(face i j) · (T_{i-k} law(Ẑ))(B)`.
* `lawN_EsetN_inter_zhat`: with `blockOp_eq_of_fixed` this gives `P(E^k_{ij} ∩ {Ẑ ∈ B}) = P(E^k_{ij}) P(Ẑ ∈ B)`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 MeasureTheory
  BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
  BipolarBusemann.Internal.Quadrant
open BipolarBusemann.Internal.Walk (Lstep Lstep_face)
open scoped ENNReal

/-- The law of `Ẑ` (junk on bad sequences). -/
def zhatLaw (W : Weights) : Measure (ℕ → Step) := W.lawN.map ZlZhatT

instance (W : Weights) : IsProbabilityMeasure (zhatLaw W) := by
  haveI : IsProbabilityMeasure W.lawN := show IsProbabilityMeasure (iidLaw W.nu) from inferInstance
  exact ⟨by rw [zhatLaw, Measure.map_apply (zl_measurable_ZhatT W) MeasurableSet.univ]; simp⟩

theorem zhatLaw_apply (W : Weights) {B : Set (ℕ → Step)} (hB : MeasurableSet B) :
    zhatLaw W B = W.lawN (ZlZhatT ⁻¹' B) :=
  Measure.map_apply (zl_measurable_ZhatT W) hB

/-- Admissible first pieces: a nonnegative word `p` and a jump `s` below `0`. -/
def Adm : Set (List Step × Step) := {x | ZlNN x.1 ∧ Lstep x.2 < -levelOf x.1}

theorem lw1_cyl_succ {p : List Step} {s : Step} {ζ : ℕ → Step} (h : ζ ∈ zl_cylL (p ++ [s])) :
    Lw1 ζ p.length = levelOf p ∧ Lw1 ζ (p.length + 1) = levelOf p + Lstep s := by
  have hl : (p ++ [s]).length = p.length + 1 := by simp
  have e1 := ZlLw1_cylL h (j := p.length) (by omega)
  have e2 := ZlLw1_cylL h (j := p.length + 1) (by omega)
  refine ⟨?_, ?_⟩
  · rw [e1, partSum_append_left _ _ le_rfl]; rfl
  · rw [e2]
    have := partSum_append_right p [s] 1
    rw [this]
    simp [partSum, levelOf, Lstep]

theorem lw1_cyl_le {p : List Step} {s : Step} {ζ : ℕ → Step} (h : ζ ∈ zl_cylL (p ++ [s]))
    {j : ℕ} (hj : j ≤ p.length) : Lw1 ζ j = (partSum p j).1 := by
  have hl : (p ++ [s]).length = p.length + 1 := by simp
  rw [ZlLw1_cylL h (by omega), partSum_append_left _ _ hj]

theorem cyl_adm_eq' {p p' : List Step} {s s' : Step} (_hx1 : ZlNN p) (hx2 : Lstep s < -levelOf p)
    (hy1 : ZlNN p') (hle : p.length ≤ p'.length) {ζ : ℕ → Step}
    (h1 : ζ ∈ zl_cylL (p ++ [s])) (h2 : ζ ∈ zl_cylL (p' ++ [s'])) : p = p' ∧ s = s' := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exfalso
    have a1 := lw1_cyl_succ h1
    have a2 := lw1_cyl_le h2 (j := p.length + 1) (by omega)
    have a3 := hy1 (p.length + 1) (by omega)
    rw [a2.symm.trans a1.2] at a3
    omega
  · have hp : p = p' := by
      refine List.ext_getElem heq fun i hi hi' => ?_
      have e1 := h1 i (by simp; omega)
      have e2 := h2 i (by simp; omega)
      rw [List.getElem_append_left hi] at e1
      rw [List.getElem_append_left hi'] at e2
      rw [← e1, ← e2]
    subst hp
    have e1 := h1 p.length (by simp)
    have e2 := h2 p.length (by simp)
    simp at e1 e2
    rw [e1] at e2
    exact ⟨rfl, e2⟩

theorem cyl_adm_eq {x y : List Step × Step} (hx : x ∈ Adm) (hy : y ∈ Adm)
    (hle : x.1.length ≤ y.1.length) {ζ : ℕ → Step}
    (h1 : ζ ∈ zl_cylL (x.1 ++ [x.2])) (h2 : ζ ∈ zl_cylL (y.1 ++ [y.2])) : x = y := by
  have := cyl_adm_eq' hx.1 hx.2 hy.1 hle h1 h2
  exact Prod.ext this.1 this.2

theorem cyl_adm_disjoint {x y : List Step × Step} (hx : x ∈ Adm) (hy : y ∈ Adm) (hne : x ≠ y) :
    Disjoint (zl_cylL (x.1 ++ [x.2])) (zl_cylL (y.1 ++ [y.2])) := by
  refine Set.disjoint_left.2 fun ζ h1 h2 => hne ?_
  rcases le_total x.1.length y.1.length with hle | hle
  · exact cyl_adm_eq hx hy hle h1 h2
  · exact (cyl_adm_eq hy hx hle h2 h1).symm


theorem take_block (p : List Step) : (p ++ [Step.east]).take p.length = p := List.take_left

theorem mem_cyl_take_iff {p : List Step} {ζ : ℕ → Step} :
    ζ ∈ zl_cylL ((p ++ [Step.east]).take p.length) ↔ ζ ∈ zl_cylL p := by
  rw [take_block]

theorem mem_block_iff {p : List Step} {s : Step} (hp : ZlNN p) (hs : Lstep s < -levelOf p)
    {ζ : ℕ → Step} :
    ζ ∈ zl_cylL (p ++ [s]) ↔ ζ ∈ ZlAev (p ++ [Step.east]) p.length ∧ ζ p.length = s := by
  have hl : (p ++ [Step.east]).length = p.length + 1 := by simp
  constructor
  · intro h
    have hc : ζ ∈ zl_cylL p := fun i hi => by
      have := h i (by simp; omega)
      rw [List.getElem_append_left hi] at this
      exact this
    have hz : ζ p.length = s := by
      have := h p.length (by simp)
      simpa using this
    refine ⟨⟨(mem_cyl_take_iff).2 hc, ?_, by simp⟩, hz⟩
    have hc' : ζ ∈ zl_cylL ((p ++ [Step.east]).take p.length) := (mem_cyl_take_iff).2 hc
    refine (zl_aev_iff hc' (by omega)).2 ⟨fun j hj => ?_, ?_⟩
    · rw [partSum_append_left _ _ hj]; exact hp j hj
    · rw [hz, partSum_append_left _ _ le_rfl]; exact hs
  · rintro ⟨⟨hc, -, -⟩, hz⟩ i hi
    have hc' : ζ ∈ zl_cylL p := (mem_cyl_take_iff).1 hc
    by_cases hip : i < p.length
    · rw [List.getElem_append_left hip]; exact hc' i hip
    · have : i = p.length := by simp at hi; omega
      subst this
      simp [hz]

theorem depsBelow_block_tau {p : List Step} {s : Step} (hp : ZlNN p) (hs : Lstep s < -levelOf p)
    (n : ℕ) : DepsBelow n (zl_cylL (p ++ [s]) ∩ {ω | zl_tauR1 ω = n}) := by
  have key : ∀ ζ ζ' : ℕ → Step, (∀ i < n, ζ i = ζ' i) →
      ζ ∈ zl_cylL (p ++ [s]) ∩ {ω | zl_tauR1 ω = n} → ζ' ∈ zl_cylL (p ++ [s]) ∩ {ω | zl_tauR1 ω = n} := by
    intro ζ ζ' h hζ
    obtain ⟨h1, h2⟩ := hζ
    obtain ⟨hA, hz⟩ := (mem_block_iff hp hs).1 h1
    have hA' := (zl_depsBelow_Aev_tau (p ++ [Step.east]) p.length n ζ ζ' h).1 ⟨hA, h2⟩
    have hlt : p.length < n := by
      obtain ⟨t, ht, htn, -⟩ := (zl_tauR1_eq_iff ζ n).1 h2
      have := hA.2.1
      rw [ht] at this
      have := Option.some.inj this
      omega
    refine ⟨(mem_block_iff hp hs).2 ⟨hA'.1, ?_⟩, hA'.2⟩
    rw [← h p.length hlt]; exact hz
  intro ζ ζ' h
  exact ⟨key ζ ζ' h, key ζ' ζ (fun i hi => (h i hi).symm)⟩


theorem zhat_block {p : List Step} {s : Step} (hp : ZlNN p) (hs : Lstep s < -levelOf p)
    {ζ : ℕ → Step} (hG : ZlGoodSeq ζ) (h : ζ ∈ zl_cylL (p ++ [s])) :
    zl_tauR1 ζ = (NRk ζ 1 : ℕ∞) ∧ ZlGoodSeq (shiftN (NRk ζ 1) ζ) ∧
      ZlZhatT ζ = appSeq (p ++ [Step.east]) (ZlZhatT (shiftN (NRk ζ 1) ζ)) := by
  have hG' := hG.shift (NRk ζ 1)
  refine ⟨zl_tauR1_of_good hG, hG', ?_⟩
  obtain ⟨hA, hz⟩ := (mem_block_iff hp hs).1 h
  have hdesc : descTime ζ 0 = some (p.length + 1) := hA.2.1
  have hNL : NLk ζ 0 = p.length + 1 := by
    unfold NLk
    rw [NRk_zero]
    unfold nlOf
    rw [hdesc]; rfl
  have hc : ζ ∈ zl_cylL p := (mem_cyl_take_iff).1 hA.1
  simp only [ZlZhatT, if_pos hG, if_pos hG']
  funext n
  have hl : (p ++ [Step.east]).length = p.length + 1 := by simp
  unfold appSeq
  by_cases h1 : n < p.length
  · rw [dif_pos (by omega), List.getElem_append_left h1]
    rw [zl_zhat_lt hG (by omega)]
    exact hc n h1
  · by_cases h2 : n = p.length
    · subst h2
      rw [dif_pos (by omega)]
      have := zl_zhat_eq hG
      rw [hNL] at this
      simpa using this
    · rw [dif_neg (by omega)]
      obtain ⟨m, rfl⟩ : ∃ m, n = p.length + 1 + m := ⟨n - p.length - 1, by omega⟩
      have := zl_zhat_add hG m
      rw [hNL] at this
      simp only [Nat.add_sub_cancel] at this
      rw [show p.length + 1 + m - (p ++ [Step.east]).length = m by omega]
      exact this


theorem wprod_block (W : Weights) (p : List Step) (s : Step) :
    zl_wprod W (p ++ [s]) = zl_wprod W p * W.nu {s} := by
  simp [zl_wprod]

/-- **Strong Markov at the end of the first piece.** -/
theorem lawN_block (W : Weights) {p : List Step} {s : Step} (hp : ZlNN p) (hs : Lstep s < -levelOf p)
    {B : Set (ℕ → Step)} (hB : MeasurableSet B) :
    W.lawN (zl_cylL (p ++ [s]) ∩ ZlZhatT ⁻¹' B) =
      zl_wprod W p * W.nu {s} * zhatLaw W (appSeq (p ++ [Step.east]) ⁻¹' B) := by
  haveI : Nonempty Step := ⟨Step.east⟩
  set A := zl_cylL (p ++ [s]) with hA
  set B' : Set (ℕ → Step) := ZlZhatT ⁻¹' (appSeq (p ++ [Step.east]) ⁻¹' B) with hB'
  have hB'm : MeasurableSet B' := (zl_measurable_ZhatT W) ((measurable_appSeq _) hB)
  have hsm := strongMarkov_inter W.nu (τ := zl_tauR1) (A := A) (B := B')
    (fun n => depsBelow_block_tau hp hs n) hB'm
  have hnull : W.lawN (A \ {ω | zl_tauR1 ω ≠ ⊤}) = 0 := by
    refine measure_mono_null (fun ζ hζ => ?_) (ae_iff.1 (zl_ae_goodSeq W))
    intro hG
    apply hζ.2
    simp only [Set.mem_ofPred_eq, zl_tauR1_of_good hG]
    exact ENat.natCast_ne_top _
  have e1 : iidLaw W.nu (A ∩ {ω | zl_tauR1 ω ≠ ⊤}) = iidLaw W.nu A := measure_inter_conull' hnull
  rw [e1] at hsm
  have hae : (A ∩ ZlZhatT ⁻¹' B : Set (ℕ → Step)) =ᵐ[W.lawN]
      (A ∩ {ω | zl_tauR1 ω ≠ ⊤} ∩ {ω | shiftN (zl_tauR1 ω).toNat ω ∈ B'} : Set (ℕ → Step)) := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [zl_ae_goodSeq W] with ζ hG
    by_cases hζ : ζ ∈ A
    · obtain ⟨h1, h2, h3⟩ := zhat_block hp hs hG hζ
      have hne : (NRk ζ 1 : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top _
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hζ, true_and, h1,
        ENat.toNat_natCast, hB', h3, ne_eq, hne, not_false_eq_true]
    · simp [hζ]
  rw [measure_congr hae]
  show iidLaw W.nu _ = _
  rw [hsm]
  have h2 : iidLaw W.nu A = zl_wprod W p * W.nu {s} := by
    rw [← wprod_block]; exact zl_prob_cylL W (p ++ [s])
  rw [h2]
  congr 1
  rw [zhatLaw_apply W ((measurable_appSeq _) hB)]
  rfl


theorem ae_exists_adm (W : Weights) :
    ∀ᵐ ζ ∂W.lawN, ZlGoodSeq ζ → ∃ x ∈ Adm, ζ ∈ zl_cylL (x.1 ++ [x.2]) := by
  filter_upwards [zl_ae_goodSeq W] with ζ hG _
  have hNL0 : 0 < NLk ζ 0 := NRk_lt_NLk hG.1 0
  set a := NLk ζ 0 - 1 with ha
  set p : List Step := (List.range a).map ζ with hp
  have hpl : p.length = a := by simp [hp]
  have hdesc : descTime ζ 0 = some (a + 1) := by
    have := zl_descTime_nlOf hG.1 0
    have h2 : nlOf ζ 0 = a + 1 := by
      have : NLk ζ 0 = nlOf ζ 0 := by unfold NLk; rw [NRk_zero]
      omega
    rwa [h2] at this
  have hcyl : ζ ∈ zl_cylL (p ++ [ζ a]) := by
    intro i hi
    have hi' : i < a + 1 := by simp [hpl] at hi; omega
    by_cases hia : i < a
    · rw [List.getElem_append_left (by omega)]
      simp [hp]
    · have : i = a := by omega
      subst this
      simp [hpl]
  have hcyl' : ζ ∈ zl_cylL ((p ++ [ζ a]).take a) := by
    rw [show a = p.length from hpl.symm, List.take_left]
    intro i hi
    have := hcyl i (by simp; omega)
    rw [List.getElem_append_left hi] at this
    exact this
  have hiff := (zl_aev_iff hcyl' (w := p ++ [ζ a]) (a := a) (by simp [hpl])).1 hdesc
  refine ⟨(p, ζ a), ⟨?_, ?_⟩, hcyl⟩
  · show ZlNN p
    intro j hj
    have := hiff.1 j (by omega)
    rwa [partSum_append_left p [ζ a] (by omega)] at this
  · show Lstep (ζ a) < -levelOf p
    have := hiff.2
    rw [partSum_append_left p [ζ a] (by omega)] at this
    unfold levelOf
    rw [hpl]
    exact this

open Classical in
theorem tsum_nu_singleton (W : Weights) (S : Set Step) :
    ∑' s : Step, (if s ∈ S then W.nu {s} else 0) = W.nu S := by
  have := Measure.tsum_indicator_apply_singleton W.nu S MeasurableSpace.measurableSet_top
  rw [← this]
  refine tsum_congr fun s => ?_
  simp [Set.indicator]


open Classical in
/-- `Ẑ = p ++ [east] ++ Ẑ'` with `(p, s)` the first piece: the law of `Ẑ` is a fixed point of `gamOp`. -/
theorem gamOp_zhatLaw (W : Weights) : gamOp W (zhatLaw W) = zhatLaw W := by
  refine Measure.ext fun B hB => ?_
  rw [gamOp_apply W _ hB, zhatLaw_apply W hB]
  set C : Set (ℕ → Step) := ZlZhatT ⁻¹' B with hC
  have hCm : MeasurableSet C := (zl_measurable_ZhatT W) hB
  set F : List Step × Step → Set (ℕ → Step) :=
    fun x => if x ∈ Adm then zl_cylL (x.1 ++ [x.2]) ∩ C else ∅ with hF
  have hFm : ∀ x, MeasurableSet (F x) := fun x => by
    by_cases hx : x ∈ Adm
    · simp only [hF, hx, ite_true]; exact (zl_measurableSet_cylL _).inter hCm
    · simp only [hF, hx, ite_false]; exact MeasurableSet.empty
  have hdisj : Pairwise (Function.onFun Disjoint F) := by
    intro x y hxy
    by_cases hx : x ∈ Adm
    · by_cases hy : y ∈ Adm
      · simp only [Function.onFun, hF, hx, hy, ite_true]
        exact (cyl_adm_disjoint hx hy hxy).mono Set.inter_subset_left Set.inter_subset_left
      · simp [Function.onFun, hF, hy]
    · simp [Function.onFun, hF, hx]
  have hae : C =ᵐ[W.lawN] ⋃ x, F x := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [ae_exists_adm W, zl_ae_goodSeq W] with ζ hex hG
    constructor
    · intro hζ
      obtain ⟨x, hx, hcyl⟩ := hex hG
      exact Set.mem_iUnion.2 ⟨x, by simp only [hF, hx, ite_true]; exact ⟨hcyl, hζ⟩⟩
    · intro hζ
      obtain ⟨x, hx⟩ := Set.mem_iUnion.1 hζ
      by_cases hxA : x ∈ Adm
      · simp only [hF, hxA, ite_true] at hx; exact hx.2
      · simp [hF, hxA] at hx
  rw [measure_congr hae, measure_iUnion hdisj hFm]
  have hterm : ∀ x : List Step × Step, W.lawN (F x) =
      if x ∈ Adm then zl_wprod W x.1 * W.nu {x.2} *
        zhatLaw W (appSeq (x.1 ++ [Step.east]) ⁻¹' B) else 0 := by
    intro x
    by_cases hx : x ∈ Adm
    · simp only [hF, hx, ite_true]; exact lawN_block W hx.1 hx.2 hB
    · simp [hF, hx]
  simp_rw [hterm]
  refine Eq.trans ?_ (tsum_prod (f := fun (a : List Step) (t : Step) =>
    if (a, t) ∈ Adm then zl_wprod W a * W.nu {t} *
      zhatLaw W (appSeq (a ++ [Step.east]) ⁻¹' B) else 0)).symm
  refine tsum_congr fun p => ?_
  by_cases hp : ZlNN p
  · have : ∀ t : Step, ((p, t) ∈ Adm) ↔ t ∈ {s | Lstep s < -levelOf p} := fun t => by
      simp [Adm, hp]
    simp only [this, hp, ite_true]
    rw [← tsum_nu_singleton W, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun t => ?_
    split_ifs <;> ring
  · have : ∀ t : Step, (p, t) ∉ Adm := fun t h => hp h.1
    simp [this, hp]


theorem walkSum_Lseq_eq (ζ : ℕ → Step) (m : ℕ) : walkSum m (Lseq ζ) = Lw1 ζ m := by
  unfold walkSum Lseq Lw1 ZwalkN
  rw [Prod.fst_sum]
  rfl

theorem mem_EsetN_iff_word (k i j : ℕ) (_hk : 1 ≤ k) (hki : k ≤ i) {ζ : ℕ → Step} :
    ζ ∈ EsetN k i j ↔ ∃ p ∈ NNset (i - k), ζ ∈ zl_cylL (p ++ [Step.face i j]) := by
  have hcast : (((i - k : ℕ)) : ℤ) = (i : ℤ) - k := by omega
  unfold EsetN
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Bset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, ⟨hB1, hB2⟩, hz⟩
    set p : List Step := (List.range n).map ζ with hp
    have hpl : p.length = n := by simp [hp]
    have hcyl : ζ ∈ zl_cylL (p ++ [Step.face i j]) := by
      intro m hm
      have hm' : m < n + 1 := by simp [hpl] at hm; omega
      by_cases hmn : m < n
      · rw [List.getElem_append_left (by omega)]
        simp [hp]
      · have : m = n := by omega
        subst this
        simp [hpl, hz]
    refine ⟨p, ⟨fun j' hj' => ?_, ?_⟩, hcyl⟩
    · rw [← lw1_cyl_le hcyl (by omega), ← walkSum_Lseq_eq]
      exact hB1 j' (by omega)
    · rw [← (lw1_cyl_succ hcyl).1, hpl, ← walkSum_Lseq_eq]
      exact hB2
  · rintro ⟨p, ⟨hp1, hp2⟩, hcyl⟩
    refine ⟨p.length, ⟨fun m hm => ?_, ?_⟩, ?_⟩
    · rw [walkSum_Lseq_eq, lw1_cyl_le hcyl hm]; exact hp1 m hm
    · rw [walkSum_Lseq_eq, (lw1_cyl_succ hcyl).1, hp2]
    · have := hcyl p.length (by simp)
      simpa using this


open Classical in
/-- `P(E^k_{ij} ∩ {Ẑ ∈ B}) = ν(face i j) · (T_{i-k} law(Ẑ))(B)`. -/
theorem lawN_EsetN_inter (W : Weights) (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i)
    {B : Set (ℕ → Step)} (hB : MeasurableSet B) :
    W.lawN (EsetN k i j ∩ ZlZhatT ⁻¹' B) =
      W.nu {Step.face i j} * blockOp W (i - k) (zhatLaw W) B := by
  set C : Set (ℕ → Step) := ZlZhatT ⁻¹' B with hC
  have hCm : MeasurableSet C := (zl_measurable_ZhatT W) hB
  set G : List Step → Set (ℕ → Step) :=
    fun p => if p ∈ NNset (i - k) then zl_cylL (p ++ [Step.face i j]) ∩ C else ∅ with hG
  have hGm : ∀ p, MeasurableSet (G p) := fun p => by
    by_cases hp : p ∈ NNset (i - k)
    · simp only [hG, hp, ite_true]; exact (zl_measurableSet_cylL _).inter hCm
    · simp only [hG, hp, ite_false]; exact MeasurableSet.empty
  have hadm : ∀ p ∈ NNset (i - k), (p, Step.face i j) ∈ Adm := fun p hp => by
    refine ⟨hp.1, ?_⟩
    simp only [Lstep_face]
    have := hp.2
    omega
  have hdisj : Pairwise (Function.onFun Disjoint G) := by
    intro p q hpq
    by_cases hp : p ∈ NNset (i - k)
    · by_cases hq : q ∈ NNset (i - k)
      · simp only [Function.onFun, hG, hp, hq, ite_true]
        have := cyl_adm_disjoint (hadm p hp) (hadm q hq) (fun h => hpq (congrArg Prod.fst h))
        exact this.mono Set.inter_subset_left Set.inter_subset_left
      · simp [Function.onFun, hG, hq]
    · simp [Function.onFun, hG, hp]
  have hset : EsetN k i j ∩ C = ⋃ p, G p := by
    ext ζ
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨p, hp, hcyl⟩ := (mem_EsetN_iff_word k i j hk hki).1 h1
      exact ⟨p, by simp only [hG, hp, ite_true]; exact ⟨hcyl, h2⟩⟩
    · rintro ⟨p, hζ⟩
      by_cases hp : p ∈ NNset (i - k)
      · simp only [hG, hp, ite_true] at hζ
        exact ⟨(mem_EsetN_iff_word k i j hk hki).2 ⟨p, hp, hζ.1⟩, hζ.2⟩
      · simp [hG, hp] at hζ
  rw [hset, measure_iUnion hdisj hGm, blockOp_apply W _ _ hB, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun p => ?_
  by_cases hp : p ∈ NNset (i - k)
  · simp only [hG, hp, ite_true]
    rw [lawN_block W hp.1 (hadm p hp).2 hB]
    ring
  · simp [hG, hp]

theorem exists_face_pos (W : Weights) : ∃ i j : ℕ, 1 ≤ i ∧ W.nu {Step.face i j} ≠ 0 := by
  by_contra H
  push Not at H
  haveI := BipolarBusemann.Internal.Walk.instSkipFreeStepLawNuMap W
  have hnull : (W.nu.map Lstep) (Set.Iic (-1 : ℤ)) = 0 := by
    rw [Measure.map_apply (measurable_of_countable _) measurableSet_Iic]
    refine measure_mono_null (t := ⋃ ij : ℕ × ℕ, if 1 ≤ ij.1 then {Step.face ij.1 ij.2} else ∅) ?_ ?_
    · intro s hs
      simp only [Set.mem_preimage, Set.mem_Iic] at hs
      cases s with
      | east => simp [Lstep, Step.vec] at hs
      | face x y =>
        simp only [Lstep_face] at hs
        refine Set.mem_iUnion.2 ⟨(x, y), ?_⟩
        have : 1 ≤ x := by omega
        simp [this]
    · refine measure_iUnion_null fun ij => ?_
      by_cases h1 : 1 ≤ ij.1
      · simp only [h1, ite_true]; exact H _ _ h1
      · simp [h1]
  have hz : ladderLaw (W.nu.map Lstep) = fun _ => 0 := by
    funext j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ladderLaw_zero
    · rw [ladderLaw_eq hj]
      have : (W.nu.map Lstep).real (Set.Iic (-(j : ℤ))) = 0 := by
        simp only [Measure.real]
        rw [measure_mono_null (t := Set.Iic (-1 : ℤ)) (fun a ha => by
          simp only [Set.mem_Iic] at ha ⊢; omega) hnull]
        simp
      rw [this]; simp
  have := hasSum_ladderLaw (p := W.nu.map Lstep)
  rw [hz] at this
  have h0 : HasSum (fun _ : ℕ => (0 : ℝ)) 0 := hasSum_zero
  exact one_ne_zero (this.unique h0)


theorem nu_east_ne_zero (W : Weights) : W.nu {Step.east} ≠ 0 := by
  haveI := BipolarBusemann.Internal.Walk.instSkipFreeStepLawNuMap W
  rw [← zl_nu_east_eq]
  exact SkipFreeStepLaw.pos_one.ne'

open Classical in
/-- `∑_{p ∈ NN_0} ν(p) = 1 / ν(east)`. -/
theorem sum_NNset_zero (W : Weights) :
    (∑' p : List Step, if p ∈ NNset 0 then zl_wprod W p else 0) * W.nu {Step.east} = 1 := by
  obtain ⟨i, j, hi, hne⟩ := exists_face_pos W
  have h1 := lawN_EsetN W i i j hi le_rfl
  have h2 := lawN_EsetN_inter W i i j hi le_rfl (MeasurableSet.univ : MeasurableSet (Set.univ : Set (ℕ → Step)))
  rw [Set.preimage_univ, Set.inter_univ, h1, Nat.sub_self, blockOp_univ, measure_univ, mul_one,
    ← BipolarBusemann.Internal.Walk.nu_singleton, ← BipolarBusemann.Internal.Walk.nu_singleton,
    div_eq_mul_inv] at h2
  have hc0 := nu_east_ne_zero W
  have hct : W.nu {Step.east} ≠ ⊤ := measure_ne_top _ _
  have hS := (ENNReal.mul_right_inj hne (measure_ne_top _ _)).1 h2.symm
  rw [hS]
  exact ENNReal.inv_mul_cancel hc0 hct


/-- **`E^k_{ij}` is independent of `Ẑ`** (walk level, `lawN`). -/
theorem lawN_EsetN_inter_zhat (W : Weights) (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i)
    {B : Set (ℕ → Step)} (hB : MeasurableSet B) :
    W.lawN (EsetN k i j ∩ ZlZhatT ⁻¹' B) = W.lawN (EsetN k i j) * W.lawN (ZlZhatT ⁻¹' B) := by
  rw [lawN_EsetN_inter W k i j hk hki hB,
    blockOp_eq_of_fixed W (gamOp_zhatLaw W) (sum_NNset_zero W), Measure.smul_apply, smul_eq_mul,
    zhatLaw_apply W hB, lawN_EsetN W k i j hk hki,
    BipolarBusemann.Internal.Walk.nu_singleton, div_eq_mul_inv, mul_assoc]
  simp only [BipolarBusemann.Internal.Walk.nu_singleton]

end BipolarUniversality.FuncEq
end
