/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.StageTau
public import BipolarBusemann.Internal.Section4.Lemma413Side
public import BipolarBusemann.Internal.Quadrant.StructureCutProp

/-!
# The left boundary of the face added at `τ` is a directed path `x_{-1} → y_J` (packet P2)

On the stage data of `E^k_{ij}` (see `StageTau.lean`) the face added at step `τ = n + 1` has left
boundary `λ_τ` followed by the `j` new upper-right missing edges.  These are consecutive edges of the
stage `m_τ` with explicit endpoints (`leftBdy_edge`, vertex chain `leftBdyVtx`), and they are all
active edges of `M_{0,∞}` (`λ_τ` by definition, the others by `ur_active`, as `R` is unbounded below).
Hence `x_{-1} = λ_τ^-` reaches `y_J = λ_{τ-1}^+` by a directed path of the half-plane quiver
`HalfPlane ζ` (`reach_xneg_yJ`), which is the reachability needed to extend the containment
`contain_arrows` (stated for paths from `x_{-1}`) to `y_J`.
-/

@[expose] public section
noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver

section
variable {ζ : ℕ → Step} {k i j n : ℕ}
variable (hk : 1 ≤ k) (hki : k ≤ i) (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1)
  (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k) (hz : ζ n = Step.face i j)

/-- vertex `t` of the left boundary of the new face. -/
def leftBdyVtx (ζ : ℕ → Step) (n k j : ℕ) (t : ℕ) : ℕ :=
  if t = 0 then (stageN ζ n).nv else if t ≤ j then (stageN ζ n).nv + k + (t - 1)
  else KState.ft (stageN ζ n)

include hk hki hpos hLn hz

theorem leftBdy_edge (t : ℕ) (ht : t ≤ j) :
    ((stageN ζ (n + 1)).edge ((stageN ζ n).E.length + k + t)).tail = leftBdyVtx ζ n k j t ∧
    ((stageN ζ (n + 1)).edge ((stageN ζ n).E.length + k + t)).head = leftBdyVtx ζ n k j (t + 1) := by
  obtain ⟨hm, -⟩ := fm_before hk hki hpos hLn
  rw [stageN_face hz]
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · have := KState.face_lam (stageN ζ n) i j
    rw [hm] at this
    rw [Nat.add_zero, this]
    simp only [KState.faceLam, leftBdyVtx]
    refine ⟨by simp; omega, ?_⟩
    by_cases hj : 0 < j
    · simp [hj]; omega
    · have : j = 0 := by omega
      subst this; simp
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have := KState.face_mR (stageN ζ n) i j (i := t') (by omega)
    rw [hm] at this
    rw [show (stageN ζ n).E.length + k + (t' + 1) = (stageN ζ n).E.length + k + 1 + t' by omega,
      this]
    simp only [leftBdyVtx]
    refine ⟨by simp; omega, ?_⟩
    by_cases h : t' + 1 < j
    · simp [h]; omega
    · simp [h]


theorem leftBdy_active (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) (t : ℕ) (ht : t ≤ j) :
    IsActiveEdge ζ ((stageN ζ n).E.length + k + t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · exact ⟨n + 1, (stage_succ_UL hk hki hpos hLn hz).2⟩
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨hm, -⟩ := fm_before hk hki hpos hLn
    have hUR : (stageN ζ (n + 1)).UR = (List.range j).map
        (fun i' => (stageN ζ n).E.length + k + 1 + i') ++ (stageN ζ n).UR := by
      rw [stageN_face hz, KState.stepFace_UR, hm]
    have hmem : (stageN ζ n).E.length + k + (t' + 1) ∈ (stageN ζ (n + 1)).UR := by
      rw [hUR]
      refine List.mem_append_left _ (List.mem_map.2 ⟨t', List.mem_range.2 (by omega), ?_⟩)
      omega
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hmem
    exact BipolarBusemann.Internal.Section4.ur_active hR A.length (n + 1) A B _ hAB rfl


theorem leftBdy_arrow (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) (t : ℕ) (ht : t ≤ j) :
    Nonempty (hpOf ζ (leftBdyVtx ζ n k j t) ⟶ hpOf ζ (leftBdyVtx ζ n k j (t + 1))) := by
  obtain ⟨hm, -⟩ := fm_before hk hki hpos hLn
  have hlen : (stageN ζ n).E.length + k + t < (stageN ζ (n + 1)).E.length := by
    rw [stageN_face hz, KState.face_len, hm]; omega
  obtain ⟨h1, h2⟩ := leftBdy_edge hk hki hpos hLn hz t ht
  refine ⟨⟨(stageN ζ n).E.length + k + t, leftBdy_active hk hki hpos hLn hz hR t ht, ?_, ?_⟩⟩
  · rw [edgeEnd_of_lt ζ hlen false]; simp [h1]; rfl
  · rw [edgeEnd_of_lt ζ hlen true]; simp [h2]; rfl

theorem leftBdy_path (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) (t : ℕ) (ht : t ≤ j + 1) :
    Nonempty (Quiver.Path (hpOf ζ (leftBdyVtx ζ n k j 0)) (hpOf ζ (leftBdyVtx ζ n k j t))) := by
  induction t with
  | zero => exact ⟨.nil⟩
  | succ t ih =>
    obtain ⟨p⟩ := ih (by omega)
    obtain ⟨e⟩ := leftBdy_arrow hk hki hpos hLn hz hR t (by omega)
    exact ⟨p.cons e⟩

/-- `x_{-1} = λ_τ^-` reaches `y_J = λ_{τ-1}^+` in `M_{0,∞}` along the left boundary of the new face. -/
theorem reach_xneg_yJ (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) :
    Nonempty (Quiver.Path (hpOf ζ (endId ζ (n + 1) false)) (hpOf ζ (endId ζ n true))) := by
  have h := leftBdy_path hk hki hpos hLn hz hR (j + 1) le_rfl
  have e0 : leftBdyVtx ζ n k j 0 = endId ζ (n + 1) false := by
    rw [endId_tau_false hk hki hpos hLn hz]; simp [leftBdyVtx]
  have e1 : leftBdyVtx ζ n k j (j + 1) = endId ζ n true := by
    simp [leftBdyVtx, endId_true, KState.ft]
  rwa [e0, e1] at h

end
end BipolarUniversality.FuncEq
end
