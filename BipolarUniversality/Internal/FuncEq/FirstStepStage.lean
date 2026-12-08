/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.FirstStepBus

/-!
# First-step analysis, part 2: stage-level structure of the first step (packet P7)

Deterministic facts about the KMSW stages of `ζ` and of the shifted walk `shiftN a ζ`:

* `ul_corr`: if the upper-left stack at time `a` is the single active edge, the upper-left stacks of `ζ`
  at times `a + s` and of `shiftN a ζ` at times `s` consist of the same *times* (list `T`);
* `yVtx_shift`: `y_1` of `M_{0,∞}` and of `M_{a,∞}` is the head of `λ_{a + t₀}` resp. `λ_{t₀}` for the
  same `t₀` (when `L ≥ 0` up to `a` and `L(a) = 0`);
* `yVtx_one_eq_zero_head`: if `L ≥ 1` on `[1, n]` along an `E^k_{ij}` structure at `n`, then
  `y_1 = λ_0^+`; in particular `y_1 = x_1` (`xk_one_eq`).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver Filter
  MeasureTheory BipolarBusemann.Infrastructure.Walk


theorem stepEast_UL_eq (s : KState) : ∃ e, s.stepEast.UL = s.UL ++ [e] := by
  cases hUR : s.UR with
  | nil => exact ⟨_, (KState.stepEast_nil_fields s hUR).2.1⟩
  | cons e UR' => exact ⟨e, (KState.stepEast_cons_fields s e UR' hUR).2.1⟩

theorem lamId_succ_eq_last (ζ : ℕ → Step) (n : ℕ) :
    lamId ζ (n + 1) = ((stageN ζ (n + 1)).UL.getLast?).getD 0 := rfl

theorem lamId_zero' (ζ : ℕ → Step) : lamId ζ 0 = 0 := by
  simp [lamId, stageN, KState.init, KState.active]

theorem ul_corr (ζ : ℕ → Step) (a : ℕ) (h : (stageN ζ a).UL = [lamId ζ a]) :
    ∀ s, ∃ T : List ℕ, (stageN ζ (a + s)).UL = T.map (fun t => lamId ζ (a + t)) ∧
      (stageN (shiftN a ζ) s).UL = T.map (lamId (shiftN a ζ)) := by
  intro s
  induction s with
  | zero =>
    refine ⟨[0], ?_, ?_⟩
    · simpa using h
    · simp [stageN, KState.init, lamId_zero']
  | succ s ih =>
    obtain ⟨T, h1, h2⟩ := ih
    have hz : (shiftN a ζ) s = ζ (a + s) := rfl
    cases hs : ζ (a + s) with
    | east =>
      have hs' : (shiftN a ζ) s = Step.east := hz.trans hs
      obtain ⟨e, he⟩ := stepEast_UL_eq (stageN ζ (a + s))
      obtain ⟨e', he'⟩ := stepEast_UL_eq (stageN (shiftN a ζ) s)
      have u1 : (stageN ζ (a + s + 1)).UL = (stageN ζ (a + s)).UL ++ [e] := by
        rw [stageN_succ_eq_stepEast hs]; exact he
      have u2 : (stageN (shiftN a ζ) (s + 1)).UL = (stageN (shiftN a ζ) s).UL ++ [e'] := by
        rw [stageN_succ_eq_stepEast hs']; exact he'
      have l1 : lamId ζ (a + s + 1) = e := by
        rw [lamId_succ_eq_last, u1]; simp
      have l2 : lamId (shiftN a ζ) (s + 1) = e' := by
        rw [lamId_succ_eq_last, u2]; simp
      refine ⟨T ++ [s + 1], ?_, ?_⟩
      · show (stageN ζ (a + s + 1)).UL = _
        rw [u1, h1]; simp; exact l1.symm
      · rw [u2, h2]; simp [l2]
    | face x y =>
      have hs' : (shiftN a ζ) s = Step.face x y := hz.trans hs
      have u1 : (stageN ζ (a + s + 1)).UL =
          (stageN ζ (a + s)).UL.take (KState.fj (stageN ζ (a + s)) x) ++
          [(stageN ζ (a + s)).E.length + KState.fm (stageN ζ (a + s)) x] := by
        rw [stageN_succ_eq_stepFace hs]; exact KState.stepFace_UL _ _ _
      have u2 : (stageN (shiftN a ζ) (s + 1)).UL =
          (stageN (shiftN a ζ) s).UL.take (KState.fj (stageN (shiftN a ζ) s) x) ++
          [(stageN (shiftN a ζ) s).E.length + KState.fm (stageN (shiftN a ζ) s) x] := by
        rw [stageN_succ_eq_stepFace hs']; exact KState.stepFace_UL _ _ _
      have hj1 : KState.fj (stageN ζ (a + s)) x = KState.faceJ T.length x := by
        unfold KState.fj; rw [h1]; simp
      have hj2 : KState.fj (stageN (shiftN a ζ) s) x = KState.faceJ T.length x := by
        unfold KState.fj; rw [h2]; simp
      have l1 : lamId ζ (a + s + 1) =
          (stageN ζ (a + s)).E.length + KState.fm (stageN ζ (a + s)) x := by
        rw [lamId_succ_eq_last, u1]; simp
      have l2 : lamId (shiftN a ζ) (s + 1) =
          (stageN (shiftN a ζ) s).E.length + KState.fm (stageN (shiftN a ζ) s) x := by
        rw [lamId_succ_eq_last, u2]; simp
      refine ⟨T.take (KState.faceJ T.length x) ++ [s + 1], ?_, ?_⟩
      · show (stageN ζ (a + s + 1)).UL = _
        rw [u1, hj1, h1, List.map_append, List.map_take]
        simp; exact l1.symm
      · rw [u2, hj2, h2, List.map_append, List.map_take]
        simp [l2]



theorem yVtx_one_eq_edgeEnd {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ m, (ZwalkN ζ m).1 ≤ c)
    (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) : yVtx ζ 1 = edgeEnd ζ (bedge ζ 0) true := by
  have h1 := leftVtxHalf_eq_bvtx hL hR 1
  have h2 := bedge_end hL hR 0
  show leftVtxHalf ζ (endId ζ 0 false) 1 = _
  rw [h1, h2]

theorem bedge_zero_spec {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ m, (ZwalkN ζ m).1 ≤ c) :
    ∃ Z : List ℕ, (stageN ζ (NLk ζ 0 - 1)).UL = bedge ζ 0 :: Z := by
  obtain ⟨z0, Z, A, Lb, hUL, hZ, -, -, -⟩ := Zblk_spec hL 0
  have hb : bedge ζ 0 = z0 := by
    unfold bedge; simp only [bst]; rw [hZ]; rfl
  refine ⟨Z, ?_⟩
  rw [hb, hUL]
  simp [NRk_zero, stageN, KState.init]



theorem L_shiftN (ζ : ℕ → Step) (a s : ℕ) :
    (ZwalkN ζ (a + s)).1 = (ZwalkN ζ a).1 + (ZwalkN (shiftN a ζ) s).1 := by
  have := congrArg Prod.fst (ZwalkN_add_shiftN ζ a s)
  simpa using this

theorem hL_shiftN_of_zero {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ m, (ZwalkN ζ m).1 ≤ c) {a : ℕ}
    (hpos : ∀ m ≤ a, 0 ≤ (ZwalkN ζ m).1) (h0 : (ZwalkN ζ a).1 = 0) :
    ∀ c : ℤ, ∃ m, (ZwalkN (shiftN a ζ) m).1 ≤ c := by
  intro c
  obtain ⟨m, hm⟩ := hL (min c (-1))
  have hma : a < m := by
    by_contra hle
    push Not at hle
    have := hpos m hle
    have := min_le_right c (-1)
    omega
  refine ⟨m - a, ?_⟩
  have := L_shiftN ζ a (m - a)
  rw [show a + (m - a) = m by omega] at this
  have := min_le_left c (-1)
  omega

/-- First descent below `0` of the walk shifted by `a` (where `L ≥ 0` up to `a` and `L(a) = 0`). -/
theorem NLk_zero_shift {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ m, (ZwalkN ζ m).1 ≤ c) {a : ℕ}
    (hpos : ∀ m ≤ a, 0 ≤ (ZwalkN ζ m).1) (h0 : (ZwalkN ζ a).1 = 0) :
    NLk ζ 0 = a + NLk (shiftN a ζ) 0 := by
  have hLa := hL_shiftN_of_zero hL hpos h0
  obtain ⟨s1, s2, s3⟩ := NLk_spec hL 0
  obtain ⟨t1, t2, t3⟩ := NLk_spec hLa 0
  simp only [NRk_zero, Lw1] at s1 s2 s3 t1 t2 t3
  have hL0 : (ZwalkN ζ 0).1 = 0 := by simp [ZwalkN]
  have hLa0 : (ZwalkN (shiftN a ζ) 0).1 = 0 := by simp [ZwalkN]
  have key : ∀ s, (ZwalkN ζ (a + s)).1 = (ZwalkN (shiftN a ζ) s).1 := fun s => by
    rw [L_shiftN, h0]; ring
  apply le_antisymm
  · by_contra hcon
    push Not at hcon
    have := s3 (a + NLk (shiftN a ζ) 0) (by omega) hcon
    rw [key, hL0] at this
    rw [hLa0] at t2
    omega
  · have hgt : a < NLk ζ 0 := by
      by_contra hle
      push Not at hle
      have := hpos _ hle
      omega
    obtain ⟨s, hs⟩ : ∃ s, NLk ζ 0 = a + s := ⟨NLk ζ 0 - a, by omega⟩
    have hs2 : (ZwalkN (shiftN a ζ) s).1 < 0 := by rw [← key, ← hs]; omega
    by_contra hcon
    push Not at hcon
    have hsl : s < NLk (shiftN a ζ) 0 := by omega
    have hs0 : 0 < s := by omega
    have := t3 s hs0 hsl
    omega


theorem UL_eq_singleton_of_zero {ζ : ℕ → Step} {a : ℕ} (hpos : ∀ m ≤ a, 0 ≤ (ZwalkN ζ m).1)
    (h0 : (ZwalkN ζ a).1 = 0) : (stageN ζ a).UL = [lamId ζ a] := by
  have h := (stage_LL_UL_before hpos).2
  have hlen : (stageN ζ a).UL.length = 1 := by omega
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hlen
  have : lamId ζ a = x := by simp [lamId, KState.active, hx]
  rw [hx, this]

/-- `y_1` of `M_{0,∞}` and of `M_{a,∞}` come from the same time `t₀`: the head of `λ_{a + t₀}`
resp. `λ_{t₀}`. -/
theorem yVtx_shift {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ m, (ZwalkN ζ m).1 ≤ c)
    (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) {a : ℕ} (hpos : ∀ m ≤ a, 0 ≤ (ZwalkN ζ m).1)
    (h0 : (ZwalkN ζ a).1 = 0) :
    ∃ t0 : ℕ, yVtx ζ 1 = some (endId ζ (a + t0) true) ∧
      yVtx (shiftN a ζ) 1 = some (endId (shiftN a ζ) t0 true) := by
  have hLa := hL_shiftN_of_zero hL hpos h0
  have hRa := hR_shiftN hR a
  have hτ := NLk_zero_shift hL hpos h0
  have hULa := UL_eq_singleton_of_zero hpos h0
  have hτa : 0 < NLk (shiftN a ζ) 0 := by
    have := (NLk_spec hLa 0).1
    simpa [NRk_zero] using this
  obtain ⟨T, h1, h2⟩ := ul_corr ζ a hULa (NLk (shiftN a ζ) 0 - 1)
  obtain ⟨Z, hZ⟩ := bedge_zero_spec hL
  obtain ⟨Z', hZ'⟩ := bedge_zero_spec hLa
  have e1 : NLk ζ 0 - 1 = a + (NLk (shiftN a ζ) 0 - 1) := by omega
  rw [e1, h1] at hZ
  rw [h2] at hZ'
  cases T with
  | nil => simp at hZ
  | cons t0 T' =>
    simp only [List.map_cons, List.cons.injEq] at hZ hZ'
    refine ⟨t0, ?_, ?_⟩
    · rw [yVtx_one_eq_edgeEnd hL hR, ← hZ.1, edgeEnd_lamId]
    · rw [yVtx_one_eq_edgeEnd hLa hRa, ← hZ'.1, edgeEnd_lamId]

/-- `L ≥ 1` on `[1, n]` implies that the first element of the upper-left stack is still `λ_0`. -/
theorem UL_head_zero {ζ : ℕ → Step} : ∀ n : ℕ, (∀ m, 1 ≤ m → m ≤ n → 1 ≤ (ZwalkN ζ m).1) →
    (stageN ζ n).UL.head? = some 0 := by
  intro n
  induction n with
  | zero => intro _; simp [stageN, KState.init]
  | succ n ih =>
    intro h
    have ih' := ih (fun m h1 h2 => h m h1 (by omega))
    have hL1 : 1 ≤ (ZwalkN ζ (n + 1)).1 := h (n + 1) (by omega) le_rfl
    cases hz : ζ n with
    | east =>
      obtain ⟨e, he⟩ := stepEast_UL_eq (stageN ζ n)
      show ((stageN ζ n).step (ζ n)).UL.head? = _
      rw [hz]
      show (stageN ζ n).stepEast.UL.head? = _
      rw [he]
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (show (stageN ζ n).UL.head?.isSome by simp [ih'])
      cases hu : (stageN ζ n).UL with
      | nil => simp [hu] at ih'
      | cons u us => simpa [hu] using ih'
    | face x y =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exfalso
        rw [ZwalkN_succ, hz] at hL1
        simp [ZwalkN, Step.vec] at hL1
        omega
      · have hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1 := fun m hm => by
          rcases Nat.eq_zero_or_pos m with rfl | hm0
          · simp [ZwalkN]
          · have := h m hm0 (by omega); omega
        obtain ⟨-, hlen⟩ := stage_LL_UL_before hpos
        have hLn : 1 ≤ (ZwalkN ζ n).1 := h n hn (by omega)
        have hstep : (ZwalkN ζ (n + 1)).1 = (ZwalkN ζ n).1 - x := by
          rw [ZwalkN_fst_succ_of_face hz]
        have hfj : KState.fj (stageN ζ n) x = ((ZwalkN ζ n).1 - x).toNat := by
          unfold KState.fj KState.faceJ
          omega
        have hfj1 : 1 ≤ KState.fj (stageN ζ n) x := by omega
        rw [stageN_succ_eq_stepFace hz, KState.stepFace_UL]
        cases hu : (stageN ζ n).UL with
        | nil => simp [hu] at ih'
        | cons u us =>
          have hu' : u = 0 := by simpa [hu] using ih'
          obtain ⟨j, hj⟩ : ∃ j, KState.fj (stageN ζ n) x = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hfj1).symm⟩
          rw [hj]
          simp [hu']

/-- `x_1 = λ_0^+`. -/
theorem xk_one_eq {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) :
    xk ζ 1 = some (endId ζ 0 true) := by
  have h1 := xk_pos hR (k := 1) (by omega)
  have h2 := eastVtx_eta hR 1
  have h3 : eastVtx ζ 1 = some (endId ζ 0 true) := by
    show (lrEntry ζ 0).bind (fun e => edgeEnd ζ e true) = _
    rw [lrEntry_zero, Option.bind_some, edgeEnd_lamId]
  have h4 : xk ζ ((1 : ℕ) : ℤ) = some (endId ζ (eta ζ 1) false) := h1
  rw [show ((1 : ℕ) : ℤ) = 1 from rfl] at h4
  rw [h4, ← h2, h3]

/-- On the data of an `E^k_{ij}` structure at `n` with `L ≥ 1` on `[1, n]`: `y_1 = λ_0^+`. -/
theorem yVtx_one_eq_zero_head {ζ : ℕ → Step} {k i j n : ℕ}
    (hL : ∀ c : ℤ, ∃ m, (ZwalkN ζ m).1 ≤ c) (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) (hk : 1 ≤ k)
    (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1) (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k)
    (hz : ζ n = Step.face i j) (hge : ∀ m, 1 ≤ m → m ≤ n → 1 ≤ (ZwalkN ζ m).1) :
    yVtx ζ 1 = some (endId ζ 0 true) := by
  have hNL := NLk_zero_eq hL hk hpos hLn hz
  obtain ⟨Z, hZ⟩ := bedge_zero_spec hL
  rw [hNL, Nat.add_sub_cancel] at hZ
  have hh := UL_head_zero (ζ := ζ) n hge
  rw [hZ] at hh
  have hb : bedge ζ 0 = 0 := by simpa using hh
  have h0 := edgeEnd_lamId ζ 0 true
  rw [lamId_zero'] at h0
  rw [yVtx_one_eq_edgeEnd hL hR, hb, h0]


end BipolarUniversality.FuncEq

end
