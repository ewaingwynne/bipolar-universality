module

public import Mathlib
public import BipolarUniversality.Internal.Section7.CellLdpUpperCore
public import BipolarUniversality.Internal.Section7.CellLdpUpperBdy

/-!
# Deterministic diameter bound of the cell
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver Filter
open BipolarUniversality.FuncEq

/-- **Deterministic upper bound for paths in the cell.**  If `|X|, |X_n| ≤ B` on `[-K, K]` and the boundary
lengths of the cell are at most `K`, then every directed path of `M_{0,n}` has at most `4 B` edges. -/
theorem cellUp_diam_bound {ξ : ℤ → Step} (n : ℕ)
    (hL : ∀ c : ℤ, ∃ m, Lw1 (shiftSeq ξ 0) m ≤ c)
    (hR : ∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ 0) m ≤ c) (X0 Xn : ℤ → ℤ)
    (hB0 : BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X0 k.1))
    (hBn : BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ (n : ℤ))
      (xk (shiftSeq ξ (n : ℤ))) (fun k => Xn k.1))
    (hadm0 : ∀ u : ℤ → HalfPlane (shiftSeq ξ 0), (∀ k : ℤ, xk (shiftSeq ξ 0) k = some (hpNat (u k))) →
      Admissible Set.univ u (seqOf (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0))))
    (hadmn : ∀ u : ℤ → HalfPlane (shiftSeq ξ (n : ℤ)),
      (∀ k : ℤ, xk (shiftSeq ξ (n : ℤ)) k = some (hpNat (u k))) →
      Admissible Set.univ u (seqOf (shiftSeq ξ (n : ℤ)) (eastVtx (shiftSeq ξ (n : ℤ)))))
    (hFut : ∀ (k : ℤ) (t v : ℕ), tauK (shiftSeq ξ 0) k = some t → xk (shiftSeq ξ 0) k = some v →
      FutureOnlyFrom ξ t (planeVtxOf ξ 0 v))
    {K B : ℕ} (hLL : (stage ξ 0 n).LL.length ≤ K) (hLR : (stage ξ 0 n).LR.length ≤ K)
    (hUR : 1 + (stage ξ 0 n).UR.length ≤ K)
    (hX0 : ∀ l : ℤ, -(K : ℤ) ≤ l → l ≤ K → |X0 l| ≤ B)
    (hXn : ∀ l : ℤ, -(K : ℤ) ≤ l → l ≤ K → |Xn l| ≤ B) :
    ∀ x y : StageVtx (stage ξ 0 n),
      XDPKind.dist XDPKind.ldp x y ≤ (((4 * B : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  intro x y
  show DirectedDistances.ldp x y ≤ _
  unfold DirectedDistances.ldp
  refine iSup_le fun p => ?_
  suffices hlen : p.length ≤ 4 * B by exact_mod_cast hlen
  by_cases h0 : p.length = 0
  · omega
  set ζ := shiftSeq ξ 0 with hζ
  have hw := (KState.good_stageN ζ n).inv.wf
  have hIn : HasInEdge (stage ξ 0 n) y.1 := by
    cases p with
    | nil => simp at h0
    | cons p' e => exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.2⟩
  have hxO : HasOutEdge (stageN ζ n) x.1 ∨ HasInEdge (stageN ζ n) x.1 := by
    by_cases hxy : x = y
    · subst hxy; exact Or.inr hIn
    · exact Or.inl (reachable_hasOut ⟨p⟩ hxy)
  obtain ⟨xl, hxl, hlive, hxlx⟩ := exists_lower_live_reachable ζ n x hxO
  obtain ⟨y1, hy1, -, hyy1⟩ := exists_upper_live_reachable ζ n y (Or.inr hIn)
  obtain ⟨v', k, hP, hk1, hkσ, hv'⟩ := upper_target hR n hy1
  obtain ⟨yu, hyu1, hyuR⟩ := preach_reachable hw y1 hP
  obtain ⟨l, hl1, hl2, hxk⟩ := lower_dict hL hR n hxl hlive
  have hcore := cellUp_core n hR X0 Xn hB0 hBn hadm0 hadmn hFut p hxlx
    (hyy1.trans hyuR) hxk hlive hk1 (hyu1.trans hv')
  have hkσ' : k ≤ sigmaRn (shiftSeq ξ 0) n := hkσ
  have hLL' : (stageN ζ n).LL.length ≤ K := hLL
  have hLR' : (stageN ζ n).LR.length ≤ K := hLR
  have hUR' : 1 + (stageN ζ n).UR.length ≤ K := hUR
  have hsR : sigmaRn (shiftSeq ξ 0) n = 1 + (stageN ζ n).UR.length := rfl
  have hs0 : sigmaR0 (shiftSeq ξ 0) n = (stageN ζ n).LR.length := rfl
  have hX1 := abs_le.1 (hX0 l (by omega) (by omega))
  have hX2 := abs_le.1 (hXn (k : ℤ) (by omega) (by omega))
  have hX3 := abs_le.1 (hXn ((sigmaRn (shiftSeq ξ 0) n : ℕ) : ℤ) (by omega) (by omega))
  have hX4 := abs_le.1 (hX0 ((sigmaR0 (shiftSeq ξ 0) n : ℕ) : ℤ) (by omega) (by omega))
  omega

end BipolarUniversality.Section7
