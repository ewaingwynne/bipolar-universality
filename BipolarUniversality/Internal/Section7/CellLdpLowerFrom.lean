module

public import Mathlib
public import BipolarUniversality.Internal.Section7.LongPath
public import BipolarUniversality.Internal.Section7.CellLdpLower
public import BipolarUniversality.Internal.Section7.CellEmbed

/-!
# Long paths with a prescribed starting vertex (Lemma 7.6, support for step 2)

A sharpening of `long_path_det` and `exists_pair_of_increment` ([BG25, Lemma 7.1]): the long directed path
produced in the cell `M_{0,τ_{-k}}` starts at the left-boundary vertex `x_{-l} = endId ζ (T_l) false`
(here `l = k - 1`), not at an unspecified vertex.  This is what the restart argument for the hat cell needs:
the path has to start at a vertex that is already connected to the root.
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory ProbabilityTheory Filter BipolarUniversality.Thm16
open BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant
open BipolarBusemann.Infrastructure.Walk BipolarBusemann.Infrastructure.Walk.Fluct
open BipolarBusemann.Internal.Walk BipolarBusemann.Lemma218 BipolarBusemann.Internal.LocalLimit
open BipolarUniversality.Walk7 BipolarUniversality.Sec7Base
open BipolarBusemann.Internal.LocalLimit.Exhaust Quiver

/-- **Long-path lemma with prescribed start** ([BG25, Lemma 7.1]): for `l < k` the cell `M_{0,τ_{-k}}`
contains a directed path from `x_{-l}` (the vertex `endId ζ (T_l) false`) of length at least
`max {U(-l) - U(-k), 0}`. -/
theorem long_path_det_from {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (u : ℤ → HalfPlane ζ) (hu : ∀ k : ℤ, xk ζ k = some (hpNat (u k)))
    (U : (↥(Set.univ : Set ℤ)) → ℤ)
    (hU : IsBusemann XDPKind.ldp Set.univ (Set.mem_univ 0) u U)
    (w : ℕ+ → HalfPlane ζ) (hw : Admissible Set.univ u w) {l k : ℕ} (hlk : l < k) :
    ∃ a b : StageVtx (stageN ζ (Tk ζ k)), a.1 = endId ζ (Tk ζ l) false ∧
      (((((max (U ⟨-(l : ℤ), Set.mem_univ _⟩ - U ⟨-(k : ℤ), Set.mem_univ _⟩) 0).toNat : ℕ) : ℕ∞) :
          WithBot ℕ∞)) ≤ XDPKind.dist XDPKind.ldp a b := by
  set n := Tk ζ k with hn
  set D : ℤ := U ⟨-(l : ℤ), Set.mem_univ _⟩ - U ⟨-(k : ℤ), Set.mem_univ _⟩ with hD
  have hsrc : hpNat (u (-(k : ℤ))) = srcVtx (stageN ζ n) := by
    have h1 := hu (-(k : ℤ))
    rw [xk_neg hL k] at h1
    rw [srcVtx_stageN_Tk hL k]
    exact (Option.some.inj h1).symm
  have hul : hpNat (u (-(l : ℤ))) = endId ζ (Tk ζ l) false := by
    have h1 := hu (-(l : ℤ))
    rw [xk_neg hL l] at h1
    exact (Option.some.inj h1).symm
  have hlt : hpNat (u (-(l : ℤ))) < (stageN ζ n).nv := by
    rw [hul]
    exact (xk_neg_first hL l n).2 ((Tk_strictMono hL).monotone hlk.le)
  by_cases hD0 : D ≤ 0
  · obtain ⟨a0, ha0⟩ : ∃ a0 : StageVtx (stageN ζ n), a0.1 = hpNat (u (-(l : ℤ))) := ⟨⟨_, hlt⟩, rfl⟩
    refine ⟨a0, a0, ha0.trans hul, ?_⟩
    have : (max D 0).toNat = 0 := by omega
    rw [this]
    exact le_ldp_of_length (Quiver.Path.nil : Quiver.Path a0 a0) le_rfl
  push Not at hD0
  obtain ⟨j, m, n', hm, hn', hmn⟩ :=
    (hU.2 w hw ⟨-(k : ℤ), Set.mem_univ _⟩ ⟨-(l : ℤ), Set.mem_univ _⟩).exists
  have hm' : XDPKind.fin? XDPKind.ldp (u (-(l : ℤ))) (w j) = some m := hm
  have hn'' : XDPKind.fin? XDPKind.ldp (u (-(k : ℤ))) (w j) = some n' := hn'
  obtain ⟨⟨P, hP⟩, -⟩ := ldp_fin_spec hm'
  obtain ⟨-, hbound⟩ := ldp_fin_spec hn''
  have hmn' : D = (m : ℤ) - n' := hmn
  rcases halfPlane_path_split hlt P with ⟨a', b', q, h1, h2, h3⟩ | ⟨a', z, q, p2, h1, h2, h3⟩
  · exact ⟨a', b', h1.trans hul, le_ldp_of_length q (by omega)⟩
  · obtain ⟨R⟩ := reachable_of_isUpperBdyVtx (ζ := ζ) hR n h2
    have hsrc' : hpOf ζ (srcVtx (stageN ζ n)) = u (-(k : ℤ)) := hsrc.symm
    have R' : Quiver.Path (u (-(k : ℤ))) (hpOf ζ z.1) := hsrc' ▸ R
    have := hbound (R'.comp p2)
    rw [Quiver.Path.length_comp] at this
    exact ⟨a', z, h1.trans hul, le_ldp_of_length q (by omega)⟩

/-- From a large Busemann increment to a long path in `M_{0,n}` starting at `x_{-(k-1)}`. -/
theorem exists_pair_from_increment {ξ : ℤ → Step} (X : (ℤ → Step) → ℤ → ℤ)
    (hO : OscZ ξ)
    (hBξ : BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (hadm : ∀ u : ℤ → HalfPlane (shiftSeq ξ 0), (∀ k : ℤ, xk (shiftSeq ξ 0) k = some (hpNat (u k))) →
      Admissible Set.univ u (seqOf (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0))))
    {m n : ℕ} (hmn : Tk (shiftSeq ξ 0) m ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {a : ℝ}
    (h : a < ((X ξ (-(k : ℤ) + 1) - X ξ (-(k : ℤ)) : ℤ) : ℝ)) :
    ∃ x y : StageVtx (stage ξ 0 n), x.1 = endId (shiftSeq ξ 0) (Tk (shiftSeq ξ 0) (k - 1)) false ∧
      (((⌈a⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.dist XDPKind.ldp x y := by
  have hL := hL_of_oscZ hO
  have hR := hR_of_oscZ hO
  obtain ⟨u, hu, hU⟩ := hBξ
  have hu' : ∀ k : ℤ, xk (shiftSeq ξ 0) k = some (hpNat (u k)) := fun k => hu k (Set.mem_univ k)
  have hlk : k - 1 < k := by omega
  obtain ⟨a', b', ha', hab⟩ := long_path_det_from (ζ := shiftSeq ξ 0) hL hR u hu'
    (fun j => X ξ j.1) hU _ (hadm u hu') hlk
  have hTk : Tk (shiftSeq ξ 0) k ≤ n :=
    le_trans ((Tk_strictMono hL).monotone hkm) hmn
  refine ⟨(stageEmb (shiftSeq ξ 0) hTk).obj a', (stageEmb (shiftSeq ξ 0) hTk).obj b', ha', ?_⟩
  refine le_trans ?_ (stageEmb_ldp_le (shiftSeq ξ 0) hTk a' b')
  refine le_trans ?_ hab
  have hk' : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  simp only [hk']
  have e : -((k : ℤ) - 1) = -(k : ℤ) + 1 := by ring
  rw [e]
  have h1 : a ≤ ((((max (X ξ (-(k : ℤ) + 1) - X ξ (-(k : ℤ))) 0).toNat : ℕ) : ℤ) : ℝ) := by
    refine le_trans h.le ?_
    exact_mod_cast le_trans (le_max_left _ _) (Int.self_le_toNat _)
  have h2 : ⌈a⌉₊ ≤ (max (X ξ (-(k : ℤ) + 1) - X ξ (-(k : ℤ))) 0).toNat := by
    refine Nat.ceil_le.2 ?_
    exact_mod_cast h1
  exact_mod_cast h2

end BipolarUniversality.Section7

end
