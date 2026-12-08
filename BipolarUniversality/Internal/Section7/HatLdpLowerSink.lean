module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatDict
public import BipolarUniversality.Internal.Section7.CellReach

/-!
# Section 7: every vertex of the hat cell reaches its sink (Lemma 7.6, step 4(c))

For the hat cell `M̂(r) = stageN ζ k` (`hatTauR r ζ = k + 1`) the upper-right boundary `UR` is empty
(`R_k = -r + 1` is the minimum of `R` up to time `k`), so the upper boundary is the chain `UL`, which is a
directed path ending at the head of the active edge `λ_k`, the sink `endId ζ k true`.  Combined with the
invariant `UpReach` (from the head of every present edge an upper-boundary vertex is reachable) this gives:

* `preach_active_head_of_UR_nil`: in a good state with `UR = []`, every vertex carrying a present edge
  reaches the head of the active edge along present edges;
* `hat_ur_nil`: `UR = []` for the hat cell;
* `hat_reach_sink`: in the quiver of the hat cell, every vertex carrying a present edge reaches the sink
  `endId ζ k true`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarUniversality

theorem preach_active_head_of_UR_nil {s : KState} (hg : KState.Good s) (hUR : s.UR = [])
    (hup : UpReach s) {v : ℕ} (hv : HasOutEdge s v ∨ HasInEdge s v) :
    PReach s v (s.edge s.active).head := by
  have hfw := FW_preach (ul_fw hg) (ul_present hg.inv.wf)
  have key : ∀ {y : ℕ}, IsUpperBdyVtx s y → PReach s y (s.edge s.active).head := by
    rintro y ⟨e, he, hey⟩
    rw [hUR, List.append_nil] at he
    obtain ⟨h1, h2⟩ := hfw.2 e he
    rcases hey with rfl | rfl
    · exact h1
    · exact h2
  rcases hv with ⟨e, he, hm, ht⟩ | ⟨e, he, hm, hh⟩
  · obtain ⟨y, hy, hr⟩ := hup e he hm
    exact (ht ▸ PReach.of_edge he hm).trans (hr.trans (key hy))
  · obtain ⟨y, hy, hr⟩ := hup e he hm
    exact (hh ▸ hr).trans (key hy)

/-- The hat cell has empty upper-right boundary. -/
theorem hat_ur_nil {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {r k : ℕ} (hr : 1 ≤ r)
    (hk : hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞)) : (stageN ζ k).UR = [] := by
  rw [hatTauR_eq_eta hR r hr] at hk
  have hk' : eta ζ r = k + 1 := by exact_mod_cast hk
  obtain ⟨-, hmin⟩ := eta_spec hR r
  have h3 := eta_eq hR r
  rw [hk'] at h3 hmin
  have hge := Rw2_succ_ge ζ k
  have hk1 : -(r : ℤ) < Rw2 ζ k := hmin k (by omega)
  have hRk : Rw2 ζ k = -(r : ℤ) + 1 := by omega
  obtain ⟨-, -, -, h4⟩ := stageN_boundary_lengths ζ k
  have hinf : -(r : ℤ) + 1 ≤ (Finset.range (k + 1)).inf' ⟨0, by simp⟩ (fun j => (ZwalkN ζ j).2) := by
    refine (Finset.le_inf'_iff _ _).2 fun j hj => ?_
    have hj' : j < k + 1 := Finset.mem_range.1 hj
    have := hmin j hj'
    simp only [Rw2] at this hRk
    omega
  have hle : (Finset.range (k + 1)).inf' ⟨0, by simp⟩ (fun j => (ZwalkN ζ j).2) ≤ Rw2 ζ k :=
    Finset.inf'_le _ (Finset.mem_range.2 (by omega))
  have : (stageN ζ k).UR.length = 0 := by
    have : ((stageN ζ k).UR.length : ℤ) = 0 := by rw [h4]; simp only [Rw2] at hRk hle; omega
    exact_mod_cast this
  exact List.length_eq_zero_iff.1 this

/-- In the hat cell every vertex carrying a present edge reaches the sink `endId ζ k true`. -/
theorem hat_reach_sink {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {r k : ℕ} (hr : 1 ≤ r)
    (hk : hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞)) (x y : StageVtx (stageN ζ k))
    (hy : y.1 = endId ζ k true) (hx : HasOutEdge (stageN ζ k) x.1 ∨ HasInEdge (stageN ζ k) x.1) :
    Quiver.Reachable x y := by
  have hg := KState.good_stageN ζ k
  have h := preach_active_head_of_UR_nil hg (hat_ur_nil hR hr hk) (upReach_stageN ζ k) hx
  refine reachable_of_preach hg.inv.wf x y ?_
  rw [hy]
  exact h

end BipolarUniversality.Section7

end
