module

public import Mathlib
public import BipolarBusemann.Internal.KMSW.GeoFace
public import BipolarBusemann.Internal.KMSW.Props
public import BipolarBusemann.Internal.Quadrant.Len
public import BipolarBusemann.Frozen.Infinite.endId
public import BipolarBusemann.Frozen.Infinite.lamId
public import BipolarUniversality.Internal.Sec8.StepFacts
public import BipolarUniversality.Internal.Sec8.Height

/-!
# Section 8: run-level invariants of the one-sided KMSW procedure

For `ζ : ℕ → Step` with every step diagonal (`east` or `face h h`) we prove, for the stages
`stageN ζ k`: persistence of the edges `λ_i` (`lamId`, `endId`), that the present edges are exactly the
`λ_i`, `i ≤ k`, that a head of `λ_i` is never the tail of `λ_j` for `j ≤ i` (time monotonicity along
directed paths), and the existence of a height function `H` with `H (tail λ_i) = L(i)` and
`H (head λ_i) = L(i) + 1` (here `L(i) = (ZwalkN ζ i).1`).
-/

@[expose] public section

open BipolarBusemann

namespace BipolarUniversality.Sec8

variable (ζ : ℕ → Step)

theorem geo_stageN (k : ℕ) : KState.Geo (stageN ζ k) := by
  rw [stageN_eq_runSteps]; exact KState.geo_runSteps _

theorem stageN_succ (k : ℕ) : stageN ζ (k + 1) = (stageN ζ k).step (ζ k) := rfl

theorem active_lt (k : ℕ) : (stageN ζ k).active < (stageN ζ k).E.length := 
  (inv_stageN ζ k).wf.lt _ (by simp [(inv_stageN ζ k).wf.active_mem])

theorem active_present (k : ℕ) : ((stageN ζ k).edge (stageN ζ k).active).missing = false :=
  (inv_stageN ζ k).wf.ul _ (inv_stageN ζ k).wf.active_mem

theorem nv_mono {i k : ℕ} (h : i ≤ k) : (stageN ζ i).nv ≤ (stageN ζ k).nv := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (step_facts (inv_stageN ζ k) (ζ k)).2.1

theorem endId_lt {i k : ℕ} (h : i ≤ k) (σ : Bool) : endId ζ i σ < (stageN ζ k).nv := by
  have h1 := (inv_stageN ζ i).wf.edge_lt (active_lt ζ i)
  have : endId ζ i σ < (stageN ζ i).nv := by
    unfold endId; cases σ <;> simp [h1.1, h1.2]
  exact this.trans_le (nv_mono ζ h)

/-- Persistence of the edges `λ_i`. -/
theorem pers {i k : ℕ} (h : i ≤ k) :
    lamId ζ i < (stageN ζ k).E.length ∧
    ((stageN ζ k).edge (lamId ζ i)).tail = endId ζ i false ∧
    ((stageN ζ k).edge (lamId ζ i)).head = endId ζ i true ∧
    ((stageN ζ k).edge (lamId ζ i)).missing = false := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨active_lt ζ i, by simp [lamId, endId], by simp [lamId, endId], active_present ζ i⟩
  | succ k _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨hl, -, hp, -⟩ := step_facts (inv_stageN ζ k) (ζ k)
    obtain ⟨e1, e2, e3⟩ := hp _ h1
    exact ⟨h1.trans_le hl, by rw [stageN_succ, e1, h2], by rw [stageN_succ, e2, h3],
      by rw [stageN_succ]; exact e3 h4⟩

theorem present_iff (k : ℕ) : ∀ e < (stageN ζ k).E.length,
    ((stageN ζ k).edge e).missing = false ↔ ∃ i ≤ k, lamId ζ i = e := by
  induction k with
  | zero =>
    intro e he
    have hE : (stageN ζ 0).E.length = 1 := by simp [stageN, KState.init]
    have : e = 0 := by omega
    subst this
    refine ⟨fun _ => ⟨0, le_rfl, ?_⟩, fun _ => by simp [stageN, KState.init, KState.edge_def]⟩
    simp [lamId, stageN, KState.active, KState.init]
  | succ k ih =>
    intro e he
    obtain ⟨hl, -, hp, hq⟩ := step_facts (inv_stageN ζ k) (ζ k)
    constructor
    · intro hm
      rcases hq e he hm with ⟨h1, h2⟩ | h
      · obtain ⟨i, hi, rfl⟩ := (ih e h1).mp h2
        exact ⟨i, by omega, rfl⟩
      · exact ⟨k + 1, le_rfl, by rw [h]; rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact (pers ζ hi).2.2.2

theorem no_out (k : ℕ) {j : ℕ} (hj : j ≤ k) : endId ζ j false ≠ endId ζ k true := by
  intro h
  obtain ⟨p1, p2, p3, p4⟩ := pers ζ hj
  apply (inv_stageN ζ k).snk_pres _ p1 p4
  rw [p2, h]
  simp only [KState.urV, List.mem_cons]
  left
  simp [endId]

theorem time_mono (k : ℕ) : ∀ i ≤ k, ∀ j ≤ k, endId ζ i true = endId ζ j false → i < j := by
  induction k with
  | zero =>
    intro i hi j hj h
    have : i = 0 := by omega
    have : j = 0 := by omega
    subst_vars
    exact absurd h.symm (no_out ζ 0 le_rfl)
  | succ k ih =>
    intro i hi j hj h
    by_cases hi' : i ≤ k
    · by_cases hj' : j ≤ k
      · exact ih i hi' j hj' h
      · omega
    · exfalso
      have hik : i = k + 1 := by omega
      subst hik
      exact no_out ζ (k + 1) hj h.symm

theorem exists_height (hζ : ∀ i, DiagStep (ζ i)) (k : ℕ) :
    ∃ H : ℕ → ℤ, HG (stageN ζ k) H (ZwalkN ζ k).1 ∧
      ∀ i ≤ k, H (endId ζ i false) = (ZwalkN ζ i).1 ∧ H (endId ζ i true) = (ZwalkN ζ i).1 + 1 := by
  induction k with
  | zero =>
    refine ⟨fun v => if v = 0 then 0 else 1, ⟨?_, ?_⟩, ?_⟩
    · intro r hr
      simp [stageN, KState.init] at hr
      subst hr; simp
    · simp [stageN, KState.init, KState.active, KState.edge_def, ZwalkN]
    · intro i hi
      have : i = 0 := by omega
      subst this
      simp [endId, stageN, KState.init, KState.active, KState.edge_def, ZwalkN]
  | succ k ih =>
    obtain ⟨H, hg, hi⟩ := ih
    obtain ⟨H', hg', hext⟩ := HG.step (inv_stageN ζ k) (geo_stageN ζ k) hg (hζ k)
    have hZ : (ZwalkN ζ (k + 1)).1 = (ZwalkN ζ k).1 + (ζ k).vec.1 := by
      rw [Internal.Quadrant.ZwalkN_succ]; rfl
    have hg'' : HG (stageN ζ (k + 1)) H' (ZwalkN ζ (k + 1)).1 := by rw [hZ]; exact hg'
    refine ⟨H', hg'', fun i hik => ?_⟩
    by_cases hik' : i ≤ k
    · rw [hext _ (endId_lt ζ hik' false), hext _ (endId_lt ζ hik' true)]
      exact hi i hik'
    · have : i = k + 1 := by omega
      subst this
      have h1 : H' (endId ζ (k + 1) false) = (ZwalkN ζ (k + 1)).1 := hg''.act
      refine ⟨h1, ?_⟩
      have := hg''.edge' (active_lt ζ (k + 1))
      have e1 : endId ζ (k + 1) false = ((stageN ζ (k + 1)).edge (stageN ζ (k + 1)).active).tail := by
        simp [endId]
      have e2 : endId ζ (k + 1) true = ((stageN ζ (k + 1)).edge (stageN ζ (k + 1)).active).head := by
        simp [endId]
      rw [e2, this, ← e1, h1]

end BipolarUniversality.Sec8
