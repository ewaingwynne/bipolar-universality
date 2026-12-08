module

public import Mathlib
public import BipolarUniversality.Internal.Section7.CellEmbed
public import BipolarUniversality.Internal.Section7.HatEdges
public import BipolarBusemann.Internal.Section4.BR2QDict
public import BipolarBusemann.Internal.Section4.Lemma412RDict

/-!
# Section 7: the hat cell sits inside the plain cell (G12, packet S7-L5)

For a step sequence `ω` with `L`, `R` unbounded below, the state `stageN (Zhat ω) (nS ω n)` is carried
into `stageN ω n` by the dictionary `DictB` of `canonQ_all` (Lemma 4.13): an edge map `ι` and a vertex map
`ν` with `edge (ι a) = (ν tail, ν head, missing)`.  Hence `dictPrefunctor` is a quiver homomorphism of the
cells and longest directed paths of the hat cell are bounded by those of the plain cell
(`hat_ldp_le_of_plain`).

With `τ̂ = η(Ẑ, r) = k + 1` (the hat hitting time `hatTauR`, `hatTauR_eq_eta`) and the east-time dictionary
`jdict ω τ̂ = η(ω, r)` (`jdict_eta_Zhat`, i.e. `τ_r = Ŝ_{τ̂_r^R}`, (7.37)), the hat map `M̂^(r) = stageN Ẑ k` is a
sub-cell of the plain cell `stageN ω n` as soon as `η(ω, r) ≤ n` (`hat_cell_ldp_det`).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open Quiver BipolarBusemann BipolarBusemann.Internal.Section4 BipolarUniversality
  BipolarBusemann.Internal.LocalLimit.Exhaust

/-- The quiver homomorphism of a dictionary. -/
def dictPrefunctor {s ŝ : KState} {D : Set ℕ} {ι ν : ℕ → ℕ} (h : DictB s ŝ D ι ν) :
    StageVtx ŝ ⥤q StageVtx s where
  obj v := ⟨ν v.1, h.νlt v.1 v.2⟩
  map {x y} e :=
    ⟨ι e.1, (h.rng e.1 e.2.1).1, by rw [h.erec e.1 e.2.1]; exact e.2.2.1,
      by rw [h.erec e.1 e.2.1]; exact congrArg ν e.2.2.2.1,
      by rw [h.erec e.1 e.2.1]; exact congrArg ν e.2.2.2.2⟩

theorem hat_ldp_le_of_plain {ω : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ω n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ω n ≤ c) {k n : ℕ} (hk : k ≤ nS ω n)
    {B : WithBot ℕ∞} (hB : ∀ a b : StageVtx (stageN ω n), XDPKind.ldp.dist a b ≤ B)
    (x y : StageVtx (stageN (Zhat ω) k)) : XDPKind.ldp.dist x y ≤ B := by
  obtain ⟨ι, ν, hd, -⟩ := canonQ_all hL hR n
  refine (stageEmb_ldp_le (Zhat ω) hk x y).trans ?_
  refine (distLdp_le_of_prefunctor (dictPrefunctor hd) _ _).trans (hB _ _)

theorem hatTauR_eq_eta {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) (r : ℕ) (hr : 1 ≤ r) :
    hatTauR r ζ = ((eta ζ r : ℕ) : ℕ∞) := by
  obtain ⟨-, h2⟩ := eta_spec hR r
  have h3 := eta_eq hR r
  rw [hatTauR_eq_coe_iff r hr]
  refine ⟨?_, h3, fun m hm1 hm2 => ?_⟩
  · by_contra hc
    have h0 : eta ζ r = 0 := by omega
    rw [h0] at h3
    simp [Rw2, ZwalkN] at h3
    omega
  · have := h2 m hm2
    intro h
    exact absurd h (by simp only [Rw2] at this; omega)

theorem nS_ge_of_ph {ω : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ω n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ω n ≤ c) {k n : ℕ} (h : ph ω k + 1 ≤ n) : k + 1 ≤ nS ω n := by
  classical
  have hinf := idxSet_infinite hL hR
  have h1 : ph ω k ∈ IdxSet ω := Nat.nth_mem_of_infinite hinf k
  have h2 : Nat.count (· ∈ IdxSet ω) (ph ω k) = k := Nat.count_nth_of_infinite hinf k
  have h3 : Nat.count (· ∈ IdxSet ω) (ph ω k + 1) = k + 1 := by
    rw [Nat.count_succ, h2]; simp [h1]
  have h4 := Nat.count_monotone (· ∈ IdxSet ω) h
  rw [h3] at h4
  exact h4

theorem eta_le_of_hatTauR_le {ζ : ℕ → Step} (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) {r n : ℕ} (hr : 1 ≤ r)
    (h : hatTauR r ζ ≤ (n : ℕ∞)) : eta ζ r ≤ n := by
  rw [hatTauR_eq_eta hR r hr] at h
  exact_mod_cast h

/-- Deterministic core of Lemma 7.5: the hat cell sits inside the plain cell of size `n`. -/
theorem hat_cell_ldp_det {ω : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ω n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ω n ≤ c) {r : ℕ} (hr : 1 ≤ r) {n : ℕ} (hn : eta ω r ≤ n)
    {B : WithBot ℕ∞} (hB : ∀ a b : StageVtx (stageN ω n), XDPKind.ldp.dist a b ≤ B) :
    ∃ k : ℕ, hatTauR r (Zhat ω) = ((k + 1 : ℕ) : ℕ∞) ∧
      ∀ x y : StageVtx (stageN (Zhat ω) k), XDPKind.ldp.dist x y ≤ B := by
  have hRz := hR_Zhat hL hR
  have hτ := hatTauR_eq_eta hRz r hr
  obtain ⟨-, h2⟩ := eta_spec hRz r
  have h3 := eta_eq hRz r
  have hpos : 1 ≤ eta (Zhat ω) r := by
    by_contra hc
    have h0 : eta (Zhat ω) r = 0 := by omega
    rw [h0] at h3
    simp [Rw2, ZwalkN] at h3
    omega
  obtain ⟨k, hk⟩ : ∃ k, eta (Zhat ω) r = k + 1 := ⟨eta (Zhat ω) r - 1, by omega⟩
  refine ⟨k, by rw [hτ, hk], ?_⟩
  have hj := jdict_eta_Zhat hL hR r
  rw [hk] at hj
  have hjd : jdict ω (k + 1) = ph ω k + 1 := by simp [jdict]
  have hle : ph ω k + 1 ≤ n := by rw [← hjd, hj]; exact hn
  exact hat_ldp_le_of_plain hL hR (nS_ge_of_ph hL hR hle |> fun h => by omega) hB

end BipolarUniversality.Section7

end
