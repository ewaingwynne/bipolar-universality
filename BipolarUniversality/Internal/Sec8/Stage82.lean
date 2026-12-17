module

public import Mathlib
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Internal.KMSW.Stage
public import BipolarUniversality.Frozen.Defs.instQuiverStageVtx
public import BipolarUniversality.Frozen.Defs.drawupMax
public import BipolarUniversality.Internal.Sec8.Run

/-!
# Section 8: directed paths in the stage maps `M⁰_{0,n}` (combinatorial core of Lemma 8.2)

For diagonal steps, in the quiver of present edges of the stage `stage ξ 0 n`:
* the length of a directed path is a height difference (`path_len_HG`);
* a nonempty directed path starts at the tail of some `λ_i` and ends at the head of some `λ_j` with
  `i ≤ j ≤ n`, because heads of present edges are sinks at their birth time (`time_mono`), so its length
  is at most `1 + D_n` (`path_len_le`);
* the upper-left boundary of the stage `t` attaining the maximal drawup is a directed path of length
  exactly `1 + D_n` (`exists_long_path`; Lemma 2.7(1) of [BGW26a], with the `+1` in (8.2) of arXiv:2612.18916v1).
-/

@[expose] public section

open BipolarBusemann

namespace BipolarUniversality.Sec8

theorem path_len_HG {s : KState} {H : ℕ → ℤ} {S : ℤ} (hg : HG s H S) :
    ∀ {x y : StageVtx s} (p : Quiver.Path x y), (p.length : ℤ) = H y.1 - H x.1 := by
  intro x y p
  induction p with
  | nil => simp
  | @cons w y' q e ih =>
    obtain ⟨e, he1, he2, he3, he4⟩ := e
    have := hg.edge' he1
    rw [Quiver.Path.length_cons]
    push_cast
    rw [he4, he3] at this
    omega

theorem Zwalk_zero (ξ : ℤ → Step) : Zwalk ξ 0 = 0 := by simp [Zwalk, incr]

theorem ZwalkN_zero_shift (ξ : ℤ → Step) (i : ℕ) : ZwalkN (shiftSeq ξ 0) i = Zwalk ξ i := by
  rw [ZwalkN_shiftSeq]
  simp [Zwalk, incr]


theorem path_shape (ζ : ℕ → Step) (n : ℕ) :
    ∀ {x y : StageVtx (stageN ζ n)} (p : Quiver.Path x y), p.length = 0 ∨
      ∃ i j : ℕ, i ≤ j ∧ j ≤ n ∧ x.1 = endId ζ i false ∧ y.1 = endId ζ j true := by
  intro x y p
  induction p with
  | nil => left; rfl
  | @cons w y' q e ih =>
    obtain ⟨e, he1, he2, he3, he4⟩ := e
    obtain ⟨jj, hjj, rfl⟩ := (present_iff ζ n e he1).mp he2
    obtain ⟨-, p2, p3, -⟩ := pers ζ hjj
    right
    rcases ih with h0 | ⟨i, j', hij, hj'n, hx, hw⟩
    · have hxw := Quiver.Path.eq_of_length_zero q h0
      subst hxw
      exact ⟨jj, jj, le_rfl, hjj, by rw [← he3, p2], by rw [← he4, p3]⟩
    · refine ⟨i, jj, ?_, hjj, hx, by rw [← he4, p3]⟩
      have : endId ζ j' true = endId ζ jj false := by rw [← hw, ← he3, p2]
      have := time_mono ζ n j' hj'n jj hjj this
      omega

theorem path_len_le (ξ : ℤ → Step) (hξ : ∀ j, DiagStep (ξ j)) (n : ℕ)
    {x y : StageVtx (stageN (shiftSeq ξ 0) n)} (p : Quiver.Path x y) :
    (p.length : ℤ) ≤ 1 + drawupMax ξ n := by
  have hζ : ∀ i, DiagStep (shiftSeq ξ 0 i) := fun i => hξ _
  obtain ⟨H, hg, hH⟩ := exists_height (shiftSeq ξ 0) hζ n
  have hlen := path_len_HG hg p
  have hD : (0 : ℤ) ≤ drawupMax ξ n := by
    unfold drawupMax
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_range.mpr (Nat.succ_pos n)))
    simp [Zwalk_zero]
  rcases path_shape (shiftSeq ξ 0) n p with h0 | ⟨i, j, hij, hjn, hx, hy⟩
  · have : (p.length : ℤ) = 0 := by exact_mod_cast h0
    omega
  · obtain ⟨-, hi2⟩ := hH i (hij.trans hjn)
    obtain ⟨hj1, hj2⟩ := hH j hjn
    have hxh := (hH i (hij.trans hjn)).1
    have hyh := (hH j hjn).2
    rw [ZwalkN_zero_shift] at hxh hyh
    have hx' : x.1 = endId (shiftSeq ξ 0) i false := hx
    have hy' : y.1 = endId (shiftSeq ξ 0) j true := hy
    rw [hx', hy', hxh, hyh] at hlen
    have hle : (Zwalk ξ j).1 - (Zwalk ξ i).1 ≤ drawupMax ξ n := by
      unfold drawupMax
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn)))
      exact sub_le_sub_left (Finset.inf'_le (fun u : ℕ => (Zwalk ξ u).1)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hij))) _
    omega


theorem present_info (ζ : ℕ → Step) {t n : ℕ} (htn : t ≤ n) {e : ℕ} (he : e ∈ (stageN ζ t).UL) :
    e < (stageN ζ n).E.length ∧ ((stageN ζ n).edge e).missing = false ∧
    ((stageN ζ n).edge e).tail = ((stageN ζ t).edge e).tail ∧
    ((stageN ζ n).edge e).head = ((stageN ζ t).edge e).head := by
  have hw := (inv_stageN ζ t).wf
  have hlt : e < (stageN ζ t).E.length := hw.lt e (by simp [he])
  obtain ⟨i, hi, rfl⟩ := (present_iff ζ t e hlt).mp (hw.ul e he)
  obtain ⟨a1, a2, a3, a4⟩ := pers ζ hi
  obtain ⟨b1, b2, b3, b4⟩ := pers ζ (hi.trans htn)
  exact ⟨b1, b4, by rw [a2, b2], by rw [a3, b3]⟩

theorem fw_path (ζ : ℕ → Step) {t n : ℕ} (htn : t ≤ n) :
    ∀ (l : List ℕ) {a b : ℕ}, l ≠ [] → (∀ e ∈ l, e ∈ (stageN ζ t).UL) →
      (stageN ζ t).FW a l b → ∃ x y : StageVtx (stageN ζ n), x.1 = a ∧ y.1 = b ∧
        ∃ p : Quiver.Path x y, p.length = l.length := by
  intro l
  induction l with
  | nil => intro a b h; exact absurd rfl h
  | cons e l ih =>
    intro a b _ hmem hfw
    rw [KState.FW_cons_iff] at hfw
    obtain ⟨h1, h2⟩ := hfw
    obtain ⟨he1, he2, he3, he4⟩ := present_info ζ htn (hmem e List.mem_cons_self)
    have hv := (inv_stageN ζ n).wf.edge_lt he1
    have ha : a < (stageN ζ n).nv := by rw [← h1, ← he3]; exact hv.1
    obtain ⟨x, hx⟩ : ∃ x : StageVtx (stageN ζ n), x.1 = a := ⟨⟨a, ha⟩, rfl⟩
    rcases eq_or_ne l [] with rfl | hl
    · rw [KState.FW_nil_iff] at h2
      have hb : b < (stageN ζ n).nv := by rw [← h2, ← he4]; exact hv.2
      obtain ⟨y, hy⟩ : ∃ y : StageVtx (stageN ζ n), y.1 = b := ⟨⟨b, hb⟩, rfl⟩
      have ed : Quiver.Hom x y := ⟨e, he1, he2, by rw [he3, h1, hx], by rw [he4, h2, hy]⟩
      exact ⟨x, y, hx, hy, Quiver.Path.nil.cons ed, by simp⟩
    · obtain ⟨z, y, hz, hy, p, hp⟩ := ih hl (fun f hf => hmem f (List.mem_cons_of_mem _ hf)) h2
      have ed : Quiver.Hom x z := ⟨e, he1, he2, by rw [he3, h1, hx], by rw [he4, hz]⟩
      refine ⟨x, y, hx, hy, (Quiver.Path.nil.cons ed).comp p, ?_⟩
      simp [hp]; omega

theorem exists_long_path (ξ : ℤ → Step) (n : ℕ) :
    ∃ (x y : StageVtx (stageN (shiftSeq ξ 0) n)) (p : Quiver.Path x y),
      (p.length : ℤ) = 1 + drawupMax ξ n := by
  obtain ⟨t, ht, hteq⟩ := Finset.exists_mem_eq_sup' (⟨0, by simp⟩ : (Finset.range (n + 1)).Nonempty)
    (fun t : ℕ => (Zwalk ξ t).1 -
      (Finset.range (t + 1)).inf' ⟨0, by simp⟩ fun u : ℕ => (Zwalk ξ u).1)
  have htn : t ≤ n := by simpa [Nat.lt_succ_iff] using ht
  set ζ := shiftSeq ξ 0 with hζ
  have hlen := (Internal.Quadrant.lengths_stageN ζ t).2.1
  have hmin : walkMin (fun j => (ZwalkN ζ j).1) t =
      (Finset.range (t + 1)).inf' ⟨0, by simp⟩ (fun u : ℕ => (Zwalk ξ u).1) := by
    unfold walkMin
    congr 1
    funext j
    rw [hζ, ZwalkN_zero_shift]
  rw [hmin, hζ, ZwalkN_zero_shift] at hlen
  have hD : drawupMax ξ n = (Zwalk ξ t).1 -
      (Finset.range (t + 1)).inf' ⟨0, by simp⟩ (fun u : ℕ => (Zwalk ξ u).1) := hteq
  have hne : (stageN ζ t).UL ≠ [] := (inv_stageN ζ t).wf.ne
  obtain ⟨a0, t1, t2, b, hfw, -, -, -⟩ := (geo_stageN ζ t).ex
  obtain ⟨x, y, -, -, p, hp⟩ := fw_path ζ htn _ hne (fun e he => he) hfw
  refine ⟨x, y, p, ?_⟩
  rw [hp, hlen, hD]
  ring

end BipolarUniversality.Sec8
