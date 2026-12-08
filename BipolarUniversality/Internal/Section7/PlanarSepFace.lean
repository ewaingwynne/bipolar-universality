module

public import Mathlib
public import BipolarUniversality.Internal.Section7.PlanarSepStep

/-!
# Planar separation along the upper boundary: the face step (packet S7-P)

`SepInv` is preserved by `KState.stepFace`.  The new boundary list replaces the consumed block of the old one
by `y` fresh vertices (and, when the face reaches the source, prepends one fresh source), and the only new
present edge is the new active edge, joining two consecutive vertices of the new list.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7.PlanarSep

open BipolarBusemann BipolarBusemann.KState

theorem SepInv.face {s : KState} (h : KState.Inv s) (hs : SepInv s) (x y : ℕ) :
    SepInv (s.stepFace x y) := by
  have hw := h.wf
  have hk : 0 < s.UL.length := List.length_pos_iff.mpr hw.ne
  have hjk : fj s x < s.UL.length := faceJ_lt x hk
  have hmj : 0 < fm s x → fj s x = 0 := faceM_pos
  have hold : ∀ f, f < s.E.length → (s.stepFace x y).edge f = s.edge f := fun f hf => face_old s x y hf
  have hULlt : ∀ g ∈ s.UL, g < s.E.length := fun g hg => hw.lt g (by simp [hg])
  have hURlt : ∀ g ∈ s.UR, g < s.E.length := fun g hg => hw.lt g (by simp [hg])
  have hUL' := stepFace_UL s x y
  have hUR' := stepFace_UR s x y
  have hnv' := stepFace_nv s x y
  have hlen := face_len s x y
  have hlam : (s.stepFace x y).edge (s.E.length + fm s x) =
      ⟨if 0 < fm s x then s.nv else fu s x, if 0 < y then s.nv + fm s x else ft s, false⟩ := by
    rw [face_lam]; rfl
  have hact : (s.stepFace x y).active = s.E.length + fm s x := by simp [KState.active, hUL']
  have hft' : ft (s.stepFace x y) = (if 0 < y then s.nv + fm s x else ft s) := by
    simp [KState.ft, hact, hlam]
  have hmR : ∀ i, i < y → (s.stepFace x y).edge (s.E.length + fm s x + 1 + i) =
      ⟨s.nv + fm s x + i, if i + 1 < y then s.nv + fm s x + i + 1 else ft s, true⟩ :=
    fun i hi => face_mR s x y hi
  have hURmap : ((s.stepFace x y).UR.map fun g => ((s.stepFace x y).edge g).head) =
      (List.range y).map (fun i => if i + 1 < y then s.nv + fm s x + i + 1 else ft s) ++
        s.UR.map fun g => (s.edge g).head := by
    rw [hUR', List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro i hi
      simp only [Function.comp, hmR i (List.mem_range.mp hi)]
    · exact List.map_congr_left fun g hg => by rw [hold g (hURlt g hg)]
  have htailsT : ((s.UL.take (fj s x)).map fun g => ((s.stepFace x y).edge g).tail) =
      (s.UL.take (fj s x)).map fun g => (s.edge g).tail :=
    List.map_congr_left fun g hg => by rw [hold g (hULlt g (List.mem_of_mem_take hg))]
  have hX : upV (s.stepFace x y) =
      (s.UL.take (fj s x)).map (fun g => (s.edge g).tail) ++
        (if 0 < fm s x then s.nv else fu s x) :: (if 0 < y then s.nv + fm s x else ft s) ::
          ((List.range y).map (fun i => if i + 1 < y then s.nv + fm s x + i + 1 else ft s) ++
            s.UR.map fun g => (s.edge g).head) := by
    unfold upV tailsV
    rw [hUL', hft', hURmap, List.map_append, htailsT]
    simp [hlam]
  have hblk : (if 0 < y then s.nv + fm s x else ft s) ::
      (List.range y).map (fun i => if i + 1 < y then s.nv + fm s x + i + 1 else ft s) =
      (List.range y).map (fun i => s.nv + fm s x + i) ++ [ft s] := by
    rcases Nat.eq_zero_or_pos y with hy | hy
    · subst hy; simp
    · simp only [hy, ↓reduceIte]
      exact blk_shift (s.nv + fm s x) y (ft s) hy
  have hfu : fu s x = (s.edge s.UL[fj s x]).tail := by
    unfold KState.fu
    rw [List.drop_eq_getElem_cons hjk]
    rfl
  have hVnd : ∀ c : ℕ, ((List.range y).map fun i => c + i).Nodup := fun c =>
    List.Nodup.map (fun a b hab => by simpa using hab) List.nodup_range
  have hupS : upV s = tailsV s ++ ft s :: s.UR.map fun g => (s.edge g).head := by
    simp [upV]
  have hadj : ∀ u v, PAdj (s.stepFace x y) u v → PAdj s u v ∨
      (u = (if 0 < fm s x then s.nv else fu s x) ∧ v = (if 0 < y then s.nv + fm s x else ft s)) ∨
      (u = (if 0 < y then s.nv + fm s x else ft s) ∧ v = (if 0 < fm s x then s.nv else fu s x)) := by
    rintro u v ⟨f, hf, hm, hx⟩
    by_cases h1 : f < s.E.length
    · rw [hold f h1] at hm hx
      exact Or.inl ⟨f, h1, hm, hx⟩
    · obtain ⟨r, rfl⟩ : ∃ r, f = s.E.length + r := ⟨f - s.E.length, by omega⟩
      by_cases h2 : r < fm s x
      · rw [face_nR s x y h2] at hm; simp at hm
      · by_cases h3 : r = fm s x
        · subst h3
          rw [hlam] at hx
          simp only at hx
          right
          rcases hx with ⟨h2, h3⟩ | ⟨h2, h3⟩
          · exact Or.inl ⟨h2.symm, h3.symm⟩
          · exact Or.inr ⟨h3.symm, h2.symm⟩
        · obtain ⟨i, rfl⟩ : ∃ i, r = fm s x + 1 + i := ⟨r - fm s x - 1, by omega⟩
          have hi : i < y := by omega
          rw [show s.E.length + (fm s x + 1 + i) = s.E.length + fm s x + 1 + i by omega,
            hmR i hi] at hm
          simp at hm
  rcases Nat.eq_zero_or_pos (fm s x) with hm0 | hm0
  · -- the face does not reach the source
    have hlt : (if 0 < fm s x then s.nv else fu s x) = fu s x := by simp [hm0]
    have htake : (s.UL.take (fj s x)).map (fun g => (s.edge g).tail) ++ [fu s x] =
        (tailsV s).take (fj s x + 1) := by
      rw [hfu, tailsV, List.map_take, List.take_add_one]
      have : (s.UL.map fun g => (s.edge g).tail)[fj s x]? = some ((s.edge s.UL[fj s x]).tail) := by
        simp [hjk]
      rw [this]; simp
    refine SepInv.of_insert (A := (tailsV s).take (fj s x + 1)) (M := (tailsV s).drop (fj s x + 1))
      (V := (List.range y).map fun i => s.nv + i) (B := ft s :: s.UR.map fun g => (s.edge g).head)
      (X := (s.UL.take (fj s x)).map fun g => (s.edge g).tail)
      (Y := (List.range y).map (fun i => if i + 1 < y then s.nv + fm s x + i + 1 else ft s) ++
            s.UR.map fun g => (s.edge g).head)
      (lt := if 0 < fm s x then s.nv else fu s x) (lh := if 0 < y then s.nv + fm s x else ft s)
      h.wf hs ?_ ?_ hX (hVnd _) ?_ ?_ ?_ hadj
    · rw [hupS, ← List.take_append_drop (fj s x + 1) (tailsV s)]; simp
    · rw [hX, hlt, ← htake]
      have := congrArg (fun l => l ++ s.UR.map fun g => (s.edge g).head) hblk
      simp only [hm0, add_zero] at this ⊢
      simp only [List.cons_append, List.append_assoc] at this ⊢
      rw [this]; simp
    · intro v hv
      simp only [List.mem_map, List.mem_range] at hv
      obtain ⟨i, -, rfl⟩ := hv; omega
    · intro v hv
      simp only [List.mem_map, List.mem_range] at hv
      obtain ⟨i, hi, rfl⟩ := hv; omega
    · omega
  · -- the face reaches the source: `j = 0`
    have hj0 := hmj hm0
    have hlt : (if 0 < fm s x then s.nv else fu s x) = s.nv := by simp [hm0]
    refine SepInv.of_insert (A := []) (M := tailsV s)
      (V := s.nv :: (List.range y).map fun i => s.nv + fm s x + i)
      (B := ft s :: s.UR.map fun g => (s.edge g).head) (X := [])
      (Y := (List.range y).map (fun i => if i + 1 < y then s.nv + fm s x + i + 1 else ft s) ++
            s.UR.map fun g => (s.edge g).head)
      (lt := if 0 < fm s x then s.nv else fu s x) (lh := if 0 < y then s.nv + fm s x else ft s)
      h.wf hs ?_ ?_ ?_ ?_ ?_ ?_ ?_ hadj
    · rw [hupS]; simp
    · rw [hX, hlt, hj0]
      have := congrArg (fun l => l ++ s.UR.map fun g => (s.edge g).head) hblk
      simp only [List.cons_append, List.append_assoc] at this ⊢
      simp [this]
    · rw [hX, hj0]; simp
    · rw [List.nodup_cons]
      refine ⟨?_, hVnd _⟩
      simp only [List.mem_map, List.mem_range, not_exists, not_and]
      intro i _; omega
    · intro v hv
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hv
      rcases hv with rfl | ⟨i, -, rfl⟩ <;> omega
    · intro v hv
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hv
      rw [hnv']
      rcases hv with rfl | ⟨i, hi, rfl⟩ <;> omega
    · omega

end BipolarUniversality.Section7.PlanarSep

end
