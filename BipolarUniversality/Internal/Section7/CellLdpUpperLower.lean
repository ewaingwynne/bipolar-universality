module

public import Mathlib
public import BipolarUniversality.Internal.Section7.CellLdpUpperBdy
public import BipolarUniversality.Internal.Section7.CellEmbed
public import BipolarBusemann.Internal.Section4.Lemma43WestMain
public import BipolarBusemann.Internal.Section4.Lemma43EastMain

/-!
# Lower-boundary dictionary for the KMSW cell
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant

/-- A vertex with a present outgoing edge in a stage map is the tail of some `λ_k`. -/
theorem hasOut_of_hasOutEdge (ζ : ℕ → Step) {s : ℕ} {v : ℕ} (hv : HasOutEdge (stageN ζ s) v) :
    HasOut ζ v := by
  obtain ⟨e, he, hm, ht⟩ := hv
  obtain ⟨i, hi, rfl⟩ := KState.present_is_lam ζ s e he hm
  exact ⟨i, by rw [endId_eq_edge_ends ζ hi false]; simpa using ht⟩

/-- A forward chain: every vertex of it is its end or the tail of one of its edges. -/
theorem FW_vtx_end_or_tail {s : KState} :
    ∀ {a b : ℕ} {l : List ℕ}, s.FW a l b → ∀ {v : ℕ},
      (v = a ∨ ∃ e ∈ l, (s.edge e).head = v) → v = b ∨ ∃ e ∈ l, (s.edge e).tail = v := by
  intro a b l
  induction l generalizing a with
  | nil =>
    intro h v hv
    have hab := KState.FW_nil_iff.1 h
    rcases hv with hv | ⟨e, he, _⟩
    · exact Or.inl (hv.trans hab)
    · simp at he
  | cons d l ih =>
    intro h v hv
    rw [KState.FW_cons_iff] at h
    obtain ⟨h1, h2⟩ := h
    rcases hv with hv | ⟨e, he, hev⟩
    · exact Or.inr ⟨d, List.mem_cons_self, h1.trans hv.symm⟩
    · rcases List.mem_cons.1 he with rfl | he'
      · rcases ih h2 (Or.inl hev.symm) with h3 | ⟨e', he'', h3⟩
        · exact Or.inl h3
        · exact Or.inr ⟨e', List.mem_cons_of_mem _ he'', h3⟩
      · rcases ih h2 (Or.inr ⟨e, he', hev⟩) with h3 | ⟨e', he'', h3⟩
        · exact Or.inl h3
        · exact Or.inr ⟨e', List.mem_cons_of_mem _ he'', h3⟩

/-- The tail of an `LL` edge is the `t`-th west vertex, `1 ≤ t ≤ |LL|`. -/
theorem westVtx_of_mem_LL (ζ : ℕ → Step) (n : ℕ) {e : ℕ} (he : e ∈ (stageN ζ n).LL) :
    ∃ t, 1 ≤ t ∧ t ≤ (stageN ζ n).LL.length ∧ westVtx ζ t = some ((stageN ζ n).edge e).tail := by
  have hw := (KState.good_stageN ζ n).inv.wf
  have hlt : e < (stageN ζ n).E.length := hw.lt e (by simp [he])
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 he
  set ℓ := (stageN ζ n).LL.length with hℓ
  have hj : ℓ - 1 - i < LLn ζ n := by simp only [LLn]; omega
  refine ⟨ℓ - 1 - i + 1, by omega, by omega, ?_⟩
  have hrev : (stageN ζ n).LL.reverse[ℓ - 1 - i]'(by simpa using hj) = e := by
    rw [List.getElem_reverse]
    have : (stageN ζ n).LL.length - 1 - (ℓ - 1 - i) = i := by omega
    simp only [this]
    exact hie
  have h1 := llEntry_eq ζ hj
  rw [hrev] at h1
  show (llEntry ζ (ℓ - 1 - i)).bind _ = _
  rw [h1, Option.bind_some, edgeEnd_eq ζ hlt false]
  simp

/-- **Lower-boundary dictionary (west half and east half).**  Every live lower-boundary vertex of the
cell `M_{0,n}` is a boundary vertex `x_l` of `M_{0,∞}` with `-|LL| ≤ l ≤ |LR|`. -/
theorem lower_dict {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ m, Lw1 ζ m ≤ c)
    (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) (n : ℕ) {v : ℕ}
    (hv : IsLowerBdyVtx (stageN ζ n) v) (hout : HasOutEdge (stageN ζ n) v) :
    ∃ l : ℤ, -((stageN ζ n).LL.length : ℤ) ≤ l ∧ l ≤ ((stageN ζ n).LR.length : ℤ) ∧
      xk ζ l = some v := by
  have hg := KState.good_stageN ζ n
  have hw := hg.inv.wf
  have hHO := hasOut_of_hasOutEdge ζ hout
  -- west vertices
  have west : ∀ t, t ≤ (stageN ζ n).LL.length → westVtx ζ t = some v →
      ∃ l : ℤ, -((stageN ζ n).LL.length : ℤ) ≤ l ∧ l ≤ ((stageN ζ n).LR.length : ℤ) ∧
        xk ζ l = some v := by
    intro t ht hwv
    have hWO : WestOut ζ t := ⟨v, hwv, hHO⟩
    obtain ⟨N, hN⟩ := (WestOut_iff_range hL t).1 hWO
    obtain ⟨k, hk⟩ := LLn_mem hL N
    have hkt : LLn ζ (Tk ζ k) = t := hk ▸ hN
    have h1 : k ≤ LLn ζ (Tk ζ k) := (LLn_Tk_strictMono hL).id_le k
    have h2 := westVtx_Tk hL k
    rw [hkt, hwv] at h2
    refine ⟨-(k : ℤ), by simp only [LLn] at h1 hkt ⊢; omega, by omega, ?_⟩
    rw [xk_neg hL k, ← Option.some.inj h2]
  obtain ⟨t1, t2, b, h1, h2, h3, h4⟩ := geo_data hg.geo hw.ne
  rw [← mem_lowerBdyVtxList_iff hg, mem_lowerBdyVtxList_def] at hv
  have hb0 : ((stageN ζ n).edge 0).tail = 0 := root_tail_eq_zero ζ n
  -- the vertex `b` is the root tail `0`, the `0`-th west vertex
  have hbroot : b = 0 := by
    have hpre := lemma_2_7_mono_LR ζ (Nat.zero_le n)
    have hLR0 : (stageN ζ 0).LR = [0] := by simp [stageN, KState.init]
    rw [hLR0] at hpre
    obtain ⟨rest, hrest⟩ := hpre
    rw [← hrest] at h4
    have := (KState.FW_cons_iff.1 h4).1
    rw [← this]; exact hb0
  have westb : westVtx ζ 0 = some 0 := by simp [westVtx, endId, stageN, KState.init, KState.active, KState.edge]
  rcases hv with rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · -- the source vertex `a_0`
    rcases FW_vtx_end_or_tail h3 (Or.inl rfl) with h | ⟨e, he, h⟩
    · exact west 0 (Nat.zero_le _) (by rw [h, hbroot]; exact westb)
    · obtain ⟨t, ht1, ht2, ht⟩ := westVtx_of_mem_LL ζ n he
      exact west t ht2 (by rw [← h]; exact ht)
  · rcases FW_vtx_end_or_tail h3 (Or.inr ⟨e, he, rfl⟩) with h | ⟨e', he', h⟩
    · exact west 0 (Nat.zero_le _) (by rw [h, hbroot]; exact westb)
    · obtain ⟨t, ht1, ht2, ht⟩ := westVtx_of_mem_LL ζ n he'
      exact west t ht2 (by rw [← h]; exact ht)
  · -- east: the head of the `i`-th `LR` edge is `x_{i+1}`
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 he
    have hlt : e < (stageN ζ n).E.length := hw.lt e (by simp [he])
    have hxk : xk ζ ((i + 1 : ℕ) : ℤ) = some ((stageN ζ n).edge e).head := by
      rw [xk_pos hR (Nat.succ_pos i)]
      have h5 := eastVtx_eta hR (i + 1)
      have h6 : eastVtx ζ (i + 1) = some ((stageN ζ n).edge e).head := by
        show (lrEntry ζ i).bind _ = _
        rw [lrEntry_eq ζ hi, hie, Option.bind_some, edgeEnd_eq ζ hlt true]
        simp
      rw [h6] at h5
      exact h5.symm
    exact ⟨((i + 1 : ℕ) : ℤ), by omega, by push_cast; omega, hxk⟩

end BipolarUniversality.Section7
