module

public import Mathlib

/-!
# Planar separation on a boundary list: the abstract combinatorics (packet S7-P)

A graph is a symmetric relation `R` on `ℕ`, and a *boundary list* `L : List ℕ` lists some of its vertices in
the order in which they occur along the boundary of a disc containing the graph.  A pair of disjoint
`R`-connected sets `K1, K2` *crosses* along `L` (`Cross L K1 K2`) if some chord of `K2` (two vertices of `K2` on
the boundary) separates two vertices of `K1` on the boundary; `Sep R L` says that this never happens
(the discrete Jordan property: two interlacing chords of the boundary are joined by intersecting paths).

The file proves that `Sep` is preserved by the three moves that generate the KMSW construction:
inserting isolated vertices into the boundary list and forgetting a segment of it
(`sep_transfer`), and adding one edge between two consecutive boundary vertices (`sep_addEdge`).
-/

@[expose] public section

namespace BipolarUniversality.Section7.PlanarSep

/-- `K` is `R`-connected: some root reaches every vertex of `K` by `R`-steps inside `K`. -/
def IsConn (R : ℕ → ℕ → Prop) (K : Set ℕ) : Prop :=
  ∃ r ∈ K, ∀ x ∈ K, Relation.ReflTransGen (fun u v => u ∈ K ∧ v ∈ K ∧ R u v) r x

/-- A chord of `K2` along the boundary list `L` separates two vertices of `K1`: there are positions
`i < j < l` and `k < i` or `l < k` with `L[i], L[l] ∈ K2` and `L[j], L[k] ∈ K1`. -/
def Cross (L : List ℕ) (K1 K2 : Set ℕ) : Prop :=
  ∃ i l j k : ℕ, i < j ∧ j < l ∧ (k < i ∨ l < k) ∧ ∃ q1 q2 u w : ℕ,
    L[i]? = some q1 ∧ L[l]? = some q2 ∧ L[j]? = some u ∧ L[k]? = some w ∧
    q1 ∈ K2 ∧ q2 ∈ K2 ∧ u ∈ K1 ∧ w ∈ K1

/-- The separation property: no two disjoint `R`-connected sets cross along `L`. -/
def Sep (R : ℕ → ℕ → Prop) (L : List ℕ) : Prop :=
  ∀ K1 K2 : Set ℕ, IsConn R K1 → IsConn R K2 → Disjoint K1 K2 → ¬ Cross L K1 K2

theorem Cross.symm {L : List ℕ} {K1 K2 : Set ℕ} (h : Cross L K1 K2) : Cross L K2 K1 := by
  obtain ⟨i, l, j, k, hij, hjl, hk, q1, q2, u, w, hq1, hq2, hu, hw, m1, m2, mu, mw⟩ := h
  rcases hk with hk | hk
  · exact ⟨k, j, i, l, hk, hij, Or.inr hjl, w, u, q1, q2, hw, hu, hq1, hq2, mw, mu, m1, m2⟩
  · exact ⟨j, k, l, i, hjl, hk, Or.inl hij, u, w, q2, q1, hu, hw, hq2, hq1, mu, mw, m2, m1⟩

theorem rtg_mono {α : Type*} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

theorem rtg_symm {α : Type*} {r : α → α → Prop} (h : ∀ a b, r a b → r b a) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (h _ _ hbc) ih

theorem IsConn.mono {R R' : ℕ → ℕ → Prop} (h : ∀ u v, R u v → R' u v) {K : Set ℕ} (hK : IsConn R K) :
    IsConn R' K := by
  obtain ⟨r, hr, hK⟩ := hK
  exact ⟨r, hr, fun z hz =>
    rtg_mono (fun a b ⟨ha, hb, hab⟩ => ⟨ha, hb, h a b hab⟩) (hK z hz)⟩

theorem Sep.mono {R R' : ℕ → ℕ → Prop} (h : ∀ u v, R' u v → R u v) {L : List ℕ} (hS : Sep R L) :
    Sep R' L := fun K1 K2 h1 h2 hd => hS K1 K2 (h1.mono h) (h2.mono h) hd

/-- A connected set with two distinct vertices has no isolated vertex. -/
theorem IsConn.exists_adj {R : ℕ → ℕ → Prop} (hR : ∀ u v, R u v → R v u) {K : Set ℕ} (hK : IsConn R K)
    {v q : ℕ} (hv : v ∈ K) (hq : q ∈ K) (hne : q ≠ v) : ∃ w, R v w := by
  obtain ⟨r, hr, hK⟩ := hK
  by_cases hvr : v = r
  · subst hvr
    rcases (hK q hq).cases_head with h | ⟨b, hb, -⟩
    · exact absurd h.symm hne
    · exact ⟨b, hb.2.2⟩
  · rcases (hK v hv).cases_tail with h | ⟨b, -, hb⟩
    · exact absurd h hvr
    · exact ⟨b, hR _ _ hb.2.2⟩

theorem IsConn.of_not_both {R : ℕ → ℕ → Prop} {x y : ℕ} {K : Set ℕ}
    (h : IsConn (fun u v => R u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) K) (hxy : ¬ (x ∈ K ∧ y ∈ K)) :
    IsConn R K := by
  obtain ⟨r, hr, hK⟩ := h
  refine ⟨r, hr, fun z hz => ?_⟩
  refine rtg_mono (fun u v huv => ?_) (hK z hz)
  obtain ⟨hu, hv, h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := huv
  · exact ⟨hu, hv, h⟩
  · exact absurd ⟨hu, hv⟩ hxy
  · exact absurd ⟨hv, hu⟩ hxy

theorem isConn_comp {R : ℕ → ℕ → Prop} {K : Set ℕ} {x : ℕ} (hx : x ∈ K) :
    IsConn R {v | v ∈ K ∧ Relation.ReflTransGen (fun u v => u ∈ K ∧ v ∈ K ∧ R u v) x v} := by
  refine ⟨x, ⟨hx, Relation.ReflTransGen.refl⟩, fun v hv => ?_⟩
  have key : ∀ v, Relation.ReflTransGen (fun u v => u ∈ K ∧ v ∈ K ∧ R u v) x v →
      Relation.ReflTransGen (fun u v => u ∈ {v | v ∈ K ∧ Relation.ReflTransGen
          (fun u v => u ∈ K ∧ v ∈ K ∧ R u v) x v} ∧
        v ∈ {v | v ∈ K ∧ Relation.ReflTransGen (fun u v => u ∈ K ∧ v ∈ K ∧ R u v) x v} ∧ R u v) x v := by
    intro v hv
    induction hv with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hab hbc ih =>
      exact ih.tail ⟨⟨hbc.1, hab⟩, ⟨hbc.2.1, hab.tail hbc⟩, hbc.2.2⟩
  exact key v hv.2

theorem split_conn {R : ℕ → ℕ → Prop} (hR : ∀ u v, R u v → R v u) {x y : ℕ} {K : Set ℕ}
    (h : IsConn (fun u v => R u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) K) (hx : x ∈ K) (hy : y ∈ K) :
    ∃ A B : Set ℕ, A ⊆ K ∧ B ⊆ K ∧ IsConn R A ∧ IsConn R B ∧ x ∈ A ∧ y ∈ B ∧
      ∀ v ∈ K, v ∈ A ∨ v ∈ B := by
  classical
  obtain ⟨r, hr, hK⟩ := h
  set RC' : ℕ → ℕ → Prop := fun u v => u ∈ K ∧ v ∈ K ∧
    (R u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) with hRC'
  set A : Set ℕ := {v | v ∈ K ∧ Relation.ReflTransGen (fun u v => u ∈ K ∧ v ∈ K ∧ R u v) x v} with hA
  set B : Set ℕ := {v | v ∈ K ∧ Relation.ReflTransGen (fun u v => u ∈ K ∧ v ∈ K ∧ R u v) y v} with hB
  have hxA : x ∈ A := ⟨hx, Relation.ReflTransGen.refl⟩
  have hyB : y ∈ B := ⟨hy, Relation.ReflTransGen.refl⟩
  have hcl : ∀ a b, Relation.ReflTransGen RC' a b → (a ∈ A ∨ a ∈ B) → (b ∈ A ∨ b ∈ B) := by
    intro a b hab
    induction hab with
    | refl => exact id
    | @tail b c hab hbc ih =>
      intro ha
      have hb := ih ha
      obtain ⟨hbK, hcK, hbc | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hbc
      · rcases hb with hb | hb
        · exact Or.inl ⟨hcK, hb.2.tail ⟨hbK, hcK, hbc⟩⟩
        · exact Or.inr ⟨hcK, hb.2.tail ⟨hbK, hcK, hbc⟩⟩
      · exact Or.inr hyB
      · exact Or.inl hxA
  have hsymm : ∀ u v, RC' u v → RC' v u := by
    intro u v ⟨hu, hv, h⟩
    refine ⟨hv, hu, ?_⟩
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (hR _ _ h)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  refine ⟨A, B, fun v hv => hv.1, fun v hv => hv.1, isConn_comp hx, isConn_comp hy, hxA, hyB, ?_⟩
  intro v hv
  have h1 : Relation.ReflTransGen RC' x v :=
    (rtg_symm hsymm (hK x hx)).trans (hK v hv)
  exact hcl x v h1 (Or.inl hxA)

theorem cross_split {L : List ℕ} {K1 K2 A B : Set ℕ} {x y t : ℕ}
    (hd : Disjoint K1 K2) (hA : A ⊆ K1) (hB : B ⊆ K1) (hAB : ∀ v ∈ K1, v ∈ A ∨ v ∈ B)
    (hx : x ∈ A) (hy : y ∈ B)
    (hpos : (L[t]? = some x ∧ L[t + 1]? = some y) ∨ (L[t]? = some y ∧ L[t + 1]? = some x))
    (hc : Cross L K1 K2) : Cross L A K2 ∨ Cross L B K2 := by
  obtain ⟨i, l, j, k, hij, hjl, hk, q1, q2, u, w, hq1, hq2, hu, hw, m1, m2, mu, mw⟩ := hc
  obtain ⟨px, py, hcx, hcy, hadj⟩ : ∃ px py : ℕ, L[px]? = some x ∧ L[py]? = some y ∧
      (px = py + 1 ∨ py = px + 1) := by
    rcases hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨t, t + 1, h1, h2, Or.inr rfl⟩
    · exact ⟨t + 1, t, h2, h1, Or.inl rfl⟩
  have hxK2 : x ∉ K2 := fun h => Set.disjoint_left.mp hd (hA hx) h
  have hyK2 : y ∉ K2 := fun h => Set.disjoint_left.mp hd (hB hy) h
  have pxi : px ≠ i := by
    rintro rfl; rw [hcx] at hq1; cases hq1; exact hxK2 m1
  have pxl : px ≠ l := by
    rintro rfl; rw [hcx] at hq2; cases hq2; exact hxK2 m2
  have pyi : py ≠ i := by
    rintro rfl; rw [hcy] at hq1; cases hq1; exact hyK2 m1
  have pyl : py ≠ l := by
    rintro rfl; rw [hcy] at hq2; cases hq2; exact hyK2 m2
  have hxo : (i < px ∧ px < l) ∨ (px < i ∨ l < px) := by omega
  have hyo : (i < py ∧ py < l) ∨ (py < i ∨ l < py) := by omega
  rcases hxo with hxi | hxo
  · rcases hyo with hyi | hyo
    · rcases hAB w mw with hwA | hwB
      · exact Or.inl ⟨i, l, px, k, hxi.1, hxi.2, hk, q1, q2, x, w, hq1, hq2, hcx, hw, m1, m2, hx, hwA⟩
      · exact Or.inr ⟨i, l, py, k, hyi.1, hyi.2, hk, q1, q2, y, w, hq1, hq2, hcy, hw, m1, m2, hy, hwB⟩
    · exfalso; omega
  · rcases hyo with hyi | hyo
    · exfalso; omega
    · rcases hAB u mu with huA | huB
      · exact Or.inl ⟨i, l, j, px, hij, hjl, hxo, q1, q2, u, x, hq1, hq2, hu, hcx, m1, m2, huA, hx⟩
      · exact Or.inr ⟨i, l, j, py, hij, hjl, hyo, q1, q2, u, y, hq1, hq2, hu, hcy, m1, m2, huB, hy⟩

/-- Adding one edge between two consecutive vertices of the boundary list preserves `Sep`. -/
theorem sep_addEdge {R : ℕ → ℕ → Prop} (hR : ∀ u v, R u v → R v u) {L : List ℕ} {x y t : ℕ}
    (hpos : (L[t]? = some x ∧ L[t + 1]? = some y) ∨ (L[t]? = some y ∧ L[t + 1]? = some x))
    (hS : Sep R L) : Sep (fun u v => R u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) L := by
  intro K1 K2 h1 h2 hd hcr
  by_cases hK1 : x ∈ K1 ∧ y ∈ K1
  · have hK2 : ¬ (x ∈ K2 ∧ y ∈ K2) := fun h => Set.disjoint_left.mp hd hK1.1 h.1
    have h2' := h2.of_not_both hK2
    obtain ⟨A, B, hA, hB, hcA, hcB, hxA, hyB, hAB⟩ := split_conn hR h1 hK1.1 hK1.2
    rcases cross_split hd hA hB hAB hxA hyB hpos hcr with h | h
    · exact hS A K2 hcA h2' (hd.mono_left hA) h
    · exact hS B K2 hcB h2' (hd.mono_left hB) h
  · by_cases hK2 : x ∈ K2 ∧ y ∈ K2
    · have h1' := h1.of_not_both hK1
      obtain ⟨A, B, hA, hB, hcA, hcB, hxA, hyB, hAB⟩ := split_conn hR h2 hK2.1 hK2.2
      rcases cross_split hd.symm hA hB hAB hxA hyB hpos hcr.symm with h | h
      · exact hS A K1 hcA h1' (hd.symm.mono_left hA) h
      · exact hS B K1 hcB h1' (hd.symm.mono_left hB) h
    · exact hS K1 K2 (h1.of_not_both hK1) (h2.of_not_both hK2) hd hcr

/-- The index map from `A ++ V ++ B` to `A ++ M ++ B` (valid off the middle block `V`). -/
def idxMap (a v m n : ℕ) : ℕ := if n < a then n else n - v + m

theorem getElem?_mid {A V B : List ℕ} {n e : ℕ} (h : (A ++ V ++ B)[n]? = some e) :
    n < A.length ∨ (A.length ≤ n ∧ n < A.length + V.length ∧ e ∈ V) ∨ A.length + V.length ≤ n := by
  by_cases h1 : n < A.length
  · exact Or.inl h1
  · by_cases h2 : n < A.length + V.length
    · right; left
      refine ⟨by omega, h2, ?_⟩
      rw [List.getElem?_append_left (by simpa using h2),
        List.getElem?_append_right (by omega)] at h
      exact List.mem_of_getElem? h
    · exact Or.inr (Or.inr (by omega))

theorem getElem?_idxMap {A M V B : List ℕ} {n : ℕ} (h : n < A.length ∨ A.length + V.length ≤ n) :
    (A ++ V ++ B)[n]? = (A ++ M ++ B)[idxMap A.length V.length M.length n]? := by
  unfold idxMap
  rcases h with h | h
  · rw [show (if n < A.length then n else n - V.length + M.length) = n by simp [h],
      List.getElem?_append_left (by simp; omega), List.getElem?_append_left h,
      List.getElem?_append_left (by simp; omega), List.getElem?_append_left h]
  · rw [show (if n < A.length then n else n - V.length + M.length) = n - V.length + M.length by
      simp [show ¬ n < A.length by omega], List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    congr 1
    simp; omega

theorem idxMap_lt {a v m n n' : ℕ} (h : n < a ∨ a + v ≤ n) (h' : n' < a ∨ a + v ≤ n') (hlt : n < n') :
    idxMap a v m n < idxMap a v m n' := by
  unfold idxMap
  split_ifs <;> omega

/-- Inserting a block `V` of isolated vertices and dropping a block `M` of the boundary list preserves
`Sep` (`V` must keep the list free of repetitions). -/
theorem sep_transfer {R : ℕ → ℕ → Prop} (hR : ∀ u v, R u v → R v u) {L L' A M V B : List ℕ}
    (hL : L = A ++ M ++ B) (hL' : L' = A ++ V ++ B) (hnd : L'.Nodup)
    (hV : ∀ v ∈ V, ∀ w, ¬ R v w) (hS : Sep R L) : Sep R L' := by
  intro K1 K2 h1 h2 hd hcr
  obtain ⟨i, l, j, k, hij, hjl, hk, q1, q2, u, w, hq1, hq2, hu, hw, m1, m2, mu, mw⟩ := hcr
  subst hL hL'
  have hlen : (A ++ V ++ B).length = (A ++ V ++ B).length := rfl
  have inj : ∀ {a b e : ℕ}, (A ++ V ++ B)[a]? = some e → (A ++ V ++ B)[b]? = some e → a = b := by
    intro a b e ha hb
    have hal : a < (A ++ V ++ B).length := (List.getElem?_eq_some_iff.1 ha).1
    exact (List.Nodup.getElem?_inj hal hnd).1 (ha.trans hb.symm)
  have n12 : q2 ≠ q1 := fun h => by
    have := inj hq2 (h ▸ hq1); omega
  have nuw : w ≠ u := fun h => by
    have := inj hw (h ▸ hu); omega
  have hq1V : q1 ∉ V := fun h => by
    obtain ⟨z, hz⟩ := h2.exists_adj hR m1 m2 n12
    exact hV q1 h z hz
  have hq2V : q2 ∉ V := fun h => by
    obtain ⟨z, hz⟩ := h2.exists_adj hR m2 m1 n12.symm
    exact hV q2 h z hz
  have huV : u ∉ V := fun h => by
    obtain ⟨z, hz⟩ := h1.exists_adj hR mu mw nuw
    exact hV u h z hz
  have hwV : w ∉ V := fun h => by
    obtain ⟨z, hz⟩ := h1.exists_adj hR mw mu nuw.symm
    exact hV w h z hz
  have adm : ∀ {n e : ℕ}, (A ++ V ++ B)[n]? = some e → e ∉ V → n < A.length ∨ A.length + V.length ≤ n := by
    intro n e h hnV
    rcases getElem?_mid h with h | ⟨-, -, h⟩ | h
    · exact Or.inl h
    · exact absurd h hnV
    · exact Or.inr h
  have ai := adm hq1 hq1V
  have al := adm hq2 hq2V
  have aj := adm hu huV
  have ak := adm hw hwV
  refine hS K1 K2 h1 h2 hd ⟨idxMap A.length V.length M.length i, idxMap A.length V.length M.length l,
    idxMap A.length V.length M.length j, idxMap A.length V.length M.length k,
    idxMap_lt ai aj hij, idxMap_lt aj al hjl, ?_, q1, q2, u, w, ?_, ?_, ?_, ?_, m1, m2, mu, mw⟩
  · rcases hk with hk | hk
    · exact Or.inl (idxMap_lt ak ai hk)
    · exact Or.inr (idxMap_lt al ak hk)
  · rw [← getElem?_idxMap ai]; exact hq1
  · rw [← getElem?_idxMap al]; exact hq2
  · rw [← getElem?_idxMap aj]; exact hu
  · rw [← getElem?_idxMap ak]; exact hw

/-- Inserting fresh vertices (larger than all vertices of the list) keeps the list free of repetitions. -/
theorem nodup_ins {A M V B : List ℕ} (h : (A ++ M ++ B).Nodup) (hV : V.Nodup)
    (hlt : ∀ v ∈ V, ∀ w ∈ A ++ M ++ B, w < v) : (A ++ V ++ B).Nodup := by
  have hAB : (A ++ B).Nodup := by
    refine h.sublist ?_
    exact (List.Sublist.append_right (List.sublist_append_left A M) B)
  rw [List.nodup_append] at hAB ⊢
  obtain ⟨hA, hB, hdisj⟩ := hAB
  refine ⟨?_, hB, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hA, hV, fun a ha v hv hav => ?_⟩
    have := hlt v hv a (by simp [ha])
    omega
  · intro a ha b hb
    rcases List.mem_append.1 ha with ha | ha
    · exact hdisj a ha b hb
    · intro hab
      have := hlt a ha b (by simp [hb])
      omega

end BipolarUniversality.Section7.PlanarSep
