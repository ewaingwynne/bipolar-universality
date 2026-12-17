module

public import Mathlib
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureDiagLawZ
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarUniversality.Frozen.Defs.diamL
public import BipolarUniversality.Frozen.Defs.diamS
public import BipolarUniversality.Frozen.Defs.drawupMax
public import BipolarUniversality.Internal.Sec8.Stage82
public import BipolarUniversality.Internal.Sec8.AeDiag
public import BipolarUniversality.Internal.Sec8.Grading

/-!
# Lemma 8.2 (`diam_L = diam_S = 1 + D_n`)

`paper.txt:L5058-5068`. For diagonal steps (almost surely) every directed path of the stage map
`M⁰_{0,n}` has length at most `1 + D_n` (`path_len_le`) and the upper-left boundary of a suitable stage
`t ≤ n` realises `1 + D_n` (`exists_long_path`); lengths between fixed endpoints agree by the grading
(`path_len_HG`), which gives the `SDP` statement.  This proves (8.1) directly, bypassing the recursion
(8.2) of arXiv:2612.18916v1.
-/

@[expose] public section

namespace BipolarUniversality.Sec8

open BipolarBusemann MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem drawup_nonneg (ξ : ℤ → Step) (n : ℕ) : (0 : ℤ) ≤ drawupMax ξ n := by
  unfold drawupMax
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_range.mpr (Nat.succ_pos n)))
  simp [Zwalk_zero]

theorem path_len_le_toNat (ξ : ℤ → Step) (hξ : ∀ j, DiagStep (ξ j)) (n : ℕ)
    {x y : StageVtx (stage ξ 0 n)} (p : Quiver.Path x y) : p.length ≤ (1 + drawupMax ξ n).toNat := by
  have h : (p.length : ℤ) ≤ 1 + drawupMax ξ n := path_len_le ξ hξ n p
  have := drawup_nonneg ξ n
  omega

/-- Deterministic core of Lemma 8.2. -/
theorem diam_eq_of_diag (ξ : ℤ → Step) (hξ : ∀ j, DiagStep (ξ j)) (n : ℕ) :
    diamL (stage ξ 0 n) = (((1 + drawupMax ξ n).toNat : ℕ∞) : WithBot ℕ∞) ∧
      diamS (stage ξ 0 n) = ((1 + drawupMax ξ n).toNat : ℕ∞) := by
  have hD := drawup_nonneg ξ n
  obtain ⟨x0, y0, p0, hp0⟩ := exists_long_path ξ n
  have hp0' : p0.length = (1 + drawupMax ξ n).toNat := by omega
  have hz : ∀ q : Quiver.Path x0 y0, q.length = p0.length := by
    obtain ⟨H, hg, -⟩ := exists_height (shiftSeq ξ 0) (fun i => hξ _) n
    intro q
    have h1 := path_len_HG hg q
    have h2 := path_len_HG hg p0
    omega
  constructor
  · unfold diamL
    apply le_antisymm
    · refine iSup_le fun x => iSup_le fun y => ?_
      show DirectedDistances.ldp x y ≤ _
      refine iSup_le fun p => ?_
      exact_mod_cast path_len_le_toNat ξ hξ n p
    · refine le_trans ?_ (le_iSup₂ (f := fun x y : StageVtx (stage ξ 0 n) => XDPKind.ldp.dist x y) x0 y0)
      show _ ≤ DirectedDistances.ldp x0 y0
      rw [← hp0']
      exact DirectedDistances.length_le_ldp p0
  · unfold diamS
    apply le_antisymm
    · refine iSup_le fun x => iSup_le fun y => iSup_le fun hne => ?_
      have hne' : DirectedDistances.sdp x y ≠ ⊤ := by
        intro h; apply hne; show ((DirectedDistances.sdp x y : ℕ∞) : WithBot ℕ∞) = ⊤
        rw [h]; rfl
      have hr : Quiver.Reachable x y := by
        by_contra hn; exact hne' (DirectedDistances.sdp_eq_top_iff_not_reachable.mpr hn)
      obtain ⟨q, hq⟩ := DirectedDistances.exists_length_eq_sdp hr
      show ((DirectedDistances.sdp x y : ℕ∞) : WithBot ℕ∞).unbotD 0 ≤ _
      rw [WithBot.unbotD_coe, ← hq]
      exact_mod_cast path_len_le_toNat ξ hξ n q
    · have hr : Quiver.Reachable x0 y0 := ⟨p0⟩
      obtain ⟨q, hq⟩ := DirectedDistances.exists_length_eq_sdp hr
      have hne : XDPKind.sdp.dist x0 y0 ≠ ⊤ := by
        show ((DirectedDistances.sdp x0 y0 : ℕ∞) : WithBot ℕ∞) ≠ ⊤
        rw [← hq]
        intro h
        rw [← WithBot.coe_top] at h
        exact ENat.natCast_ne_top _ (WithBot.coe_injective h)
      refine le_trans ?_ (le_iSup₂_of_le x0 y0 (le_iSup (fun _ : XDPKind.sdp.dist x0 y0 ≠ ⊤ =>
        (XDPKind.sdp.dist x0 y0).unbotD 0) hne))
      show _ ≤ ((DirectedDistances.sdp x0 y0 : ℕ∞) : WithBot ℕ∞).unbotD 0
      rw [WithBot.unbotD_coe, ← hq, hz q, hp0']

/-- Lemma 8.2. -/
theorem lemma_8_2_proof (D : DiagWeights) :
    ∀ᵐ ξ ∂D.lawZ, ∀ n : ℕ,
      diamL (stage ξ 0 n) = (((1 + drawupMax ξ n).toNat : ℕ∞) : WithBot ℕ∞) ∧
      diamS (stage ξ 0 n) = ((1 + drawupMax ξ n).toNat : ℕ∞) := by
  filter_upwards [ae_lawZ_diag D] with ξ hξ
  exact fun n => diam_eq_of_diag ξ hξ n

end BipolarUniversality.Sec8
