module

public import Mathlib
public import BipolarUniversality.Internal.Section7.CellSdpDictUL

/-!
# Section 7: record times and the upper-left list (Lemma 7.6, route step 1)

Threshold version of `ul_stack`: if `L(n + T)` is strictly below `L(m)` for `n ≤ m < n + T` (a strict record
time of `L` seen from time `n`) and the drop does not go below the running minimum `walkMin (Lw1 ζ) n`, then
with `p = L(n + T) - walkMin n` the prefix of `UL(n)` up to position `p` is preserved on `[n, n + T - 1]`, and
`endId ζ (n + T) false` is the tail of the `p`-th upper-left edge of the stage `n` (`ul_record_endId`).
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant

/-- Under the record hypotheses the running minimum is frozen on `[n, n + T - 1]`. -/
theorem record_walkMin_eq (ζ : ℕ → Step) (n T : ℕ)
    (hlt : ∀ m, n ≤ m → m < n + T → Lw1 ζ (n + T) < Lw1 ζ m)
    (hge : walkMin (Lw1 ζ) n ≤ Lw1 ζ (n + T)) {d : ℕ} (hd : d < T) :
    walkMin (Lw1 ζ) (n + d) = walkMin (Lw1 ζ) n := by
  obtain ⟨j, hj, hjeq⟩ := walkMin_attained (Lw1 ζ) (n + d)
  have h1 : walkMin (Lw1 ζ) (n + d) ≤ walkMin (Lw1 ζ) n := by
    obtain ⟨j', hj', hj'eq⟩ := walkMin_attained (Lw1 ζ) n
    rw [hj'eq]; exact walkMin_le (Lw1 ζ) (by omega)
  by_cases hjn : j ≤ n
  · have := walkMin_le (Lw1 ζ) hjn
    omega
  · have := hlt j (by omega) (by omega)
    omega

/-- Prefix preservation and length bound on `[n, n + T - 1]`. -/
theorem record_prefix (ζ : ℕ → Step) (n T : ℕ)
    (hlt : ∀ m, n ≤ m → m < n + T → Lw1 ζ (n + T) < Lw1 ζ m)
    (hge : walkMin (Lw1 ζ) n ≤ Lw1 ζ (n + T)) (p : ℕ) (hp : (p : ℤ) = Lw1 ζ (n + T) - walkMin (Lw1 ζ) n) :
    ∀ d, d < T → (stageN ζ (n + d)).UL.take (p + 1) = (stageN ζ n).UL.take (p + 1) ∧
      p + 2 ≤ (stageN ζ (n + d)).UL.length := by
  have hlen : ∀ d, d < T → p + 2 ≤ (stageN ζ (n + d)).UL.length := by
    intro d hd
    have h1 := UL_length_eq ζ (n + d)
    have h2 := record_walkMin_eq ζ n T hlt hge hd
    have h3 := hlt (n + d) (by omega) (by omega)
    omega
  intro d
  induction d with
  | zero => intro hd; exact ⟨rfl, hlen 0 hd⟩
  | succ d ih =>
    intro hd
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    refine ⟨?_, hlen _ hd⟩
    have hA := inv_stageN ζ (n + d)
    have hS : stageN ζ (n + (d + 1)) = (stageN ζ (n + d)).step (ζ (n + d)) := rfl
    rw [hS]
    cases hz : ζ (n + d) with
    | east =>
      obtain ⟨e', hUL, -⟩ := sdpDict_east_data hA
      rw [hUL, List.take_append_of_le_length (by omega)]
      exact ih1
    | face x y =>
      obtain ⟨hUL, -⟩ := sdpDict_face_data (A := stageN ζ (n + d)) x y
      have hl := hlen (d + 1) hd
      rw [hS, hz, hUL] at hl
      simp only [List.length_append, List.length_take, List.length_singleton] at hl
      rw [hUL, List.take_append_of_le_length (by simp only [List.length_take]; omega),
        List.take_take, min_eq_left (by omega)]
      exact ih1

/-- **Record time to upper-left position.**  If `T > 0` is a strict record time of `L` seen from time `n`
whose drop stays above the running minimum, then `endId ζ (n + T) false` is the tail of the `p`-th upper-left
edge of the stage `n`, where `p = L(n + T) - walkMin n`. -/
theorem ul_record_endId (ζ : ℕ → Step) (n T : ℕ) (hT : 0 < T)
    (hlt : ∀ m, n ≤ m → m < n + T → Lw1 ζ (n + T) < Lw1 ζ m)
    (hge : walkMin (Lw1 ζ) n ≤ Lw1 ζ (n + T)) (p : ℕ) (hp : (p : ℤ) = Lw1 ζ (n + T) - walkMin (Lw1 ζ) n) :
    ∃ e0, (stageN ζ n).UL[p]? = some e0 ∧ endId ζ (n + T) false = ((stageN ζ n).edge e0).tail := by
  obtain ⟨d, hd⟩ : ∃ d, T = d + 1 := ⟨T - 1, by omega⟩
  obtain ⟨hpre, hlen⟩ := record_prefix ζ n T hlt hge p hp d (by omega)
  have hwm := record_walkMin_eq ζ n T hlt hge (d := d) (by omega)
  have hA := inv_stageN ζ (n + d)
  have hS : stageN ζ (n + T) = (stageN ζ (n + d)).step (ζ (n + d)) := by
    rw [hd, ← Nat.add_assoc]; rfl
  have hLs := Lw1_succ ζ (n + d)
  have hnT : n + T = n + d + 1 := by omega
  have hltm := hlt (n + d) (by omega) (by omega)
  have hlenE := UL_length_eq ζ (n + d)
  have hUp : (stageN ζ (n + d)).UL[p]? = (stageN ζ n).UL[p]? := by
    have h1 := congrArg (fun l => l[p]?) hpre
    simp only [List.getElem?_take] at h1
    simpa using h1
  have hpl : p < (stageN ζ (n + d)).UL.length := by omega
  obtain ⟨e0, he0⟩ : ∃ e0, (stageN ζ n).UL[p]? = some e0 := by
    rw [← hUp]; exact ⟨_, List.getElem?_eq_getElem hpl⟩
  refine ⟨e0, he0, ?_⟩
  have he0' : (stageN ζ (n + d)).UL[p]? = some e0 := by rw [hUp]; exact he0
  have hlt0 : e0 < (stageN ζ n).E.length :=
    (inv_stageN ζ n).wf.lt e0 (by simp [List.mem_of_getElem? he0])
  have htl : ((stageN ζ (n + d)).edge e0).tail = ((stageN ζ n).edge e0).tail :=
    (stageN_edge_old ζ (Nat.le_add_right n d) hlt0).2.1
  cases hz : ζ (n + d) with
  | east =>
    rw [hz] at hLs; simp only [Step.vec] at hLs
    rw [hnT] at hlt hge hp; omega
  | face x y =>
    rw [hz] at hLs; simp only [Step.vec] at hLs
    rw [← hnT] at hLs
    obtain ⟨hUL, hact, htail, -⟩ := sdpDict_face_data (A := stageN ζ (n + d)) x y
    have hk := hlenE
    have hxle : x ≤ (stageN ζ (n + d)).UL.length - 1 := by omega
    have hfj : KState.fj (stageN ζ (n + d)) x = p := by
      unfold KState.fj KState.faceJ
      have : min ((stageN ζ (n + d)).UL.length - 1) x = x := by omega
      rw [this]; omega
    have hfm : KState.fm (stageN ζ (n + d)) x = 0 := by
      unfold KState.fm KState.faceM
      have : min ((stageN ζ (n + d)).UL.length - 1) x = x := by omega
      rw [this]; omega
    have hfu : KState.fu (stageN ζ (n + d)) x =
        ((stageN ζ (n + d)).edge ((stageN ζ (n + d)).UL[p])).tail := by
      unfold KState.fu
      rw [hfj, List.drop_eq_getElem_cons hpl]
      rfl
    have hee : (stageN ζ (n + d)).UL[p] = e0 := Option.some.inj
      ((List.getElem?_eq_getElem hpl).symm.trans he0')
    rw [endId_false_eq', hS, hz, hact, htail, hfm]
    simp only [Nat.lt_irrefl, ↓reduceIte]
    rw [hfu, hee, htl]

end BipolarUniversality.Section7

end
