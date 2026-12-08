module

public import Mathlib
public import BipolarUniversality.Internal.Section7.CellLdpLower
public import BipolarUniversality.Internal.Section7.BdyTimes

/-!
# The deterministic SDP lower bound of Corollary 1.13, bullet 3 (packet S7-F, [BG25, Lemma 7.5])

For a Busemann function `X` of `M_{0,∞}` for SDP along `{x_k}` with an admissible sequence, and every path
`x_0 → x_r` in the half-plane map `M_{0,∞}`:  `-X(r) ≤ length`  (the triangle inequality against the
Busemann differences, [BG25, Lemma 7.5]).  Since the cell `M_{0,n}` embeds in `M_{0,∞}`, this gives
`SDP_{M_{0,n}}(x_0, x_r) ≥ -X(r)` for every `x_r` that is a head of a lower-right boundary edge of the cell
(i.e. `η_{r-1} ≤ n`).

* `sdp_busemann_le_length`: the half-plane inequality `-X(r) ≤ p.length` for a path `p : u 0 ⟶* u r`.
* `exists_sdp_pair_of_busemann`: the cell statement.
-/

public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann MeasureTheory ProbabilityTheory BipolarUniversality.Thm16
open BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant
open BipolarBusemann.Internal.LocalLimit BipolarBusemann.Internal.LocalLimit.Exhaust Quiver

/-- Unpacking `sdp.fin? a b = some m`. -/
theorem sdp_fin_spec {V : Type*} [Quiver V] {a b : V} {m : ℕ}
    (h : XDPKind.fin? XDPKind.sdp a b = some m) :
    DirectedDistances.sdp a b = (m : ℕ∞) := by
  classical
  unfold XDPKind.fin? at h
  split_ifs at h with hex
  have h1 : m = hex.choose := (Option.some.inj h).symm
  have h2 := hex.choose_spec
  rw [← h1] at h2
  change (((DirectedDistances.sdp a b : ℕ∞)) : WithBot ℕ∞) = (((m : ℕ) : ℕ∞) : WithBot ℕ∞) at h2
  exact WithBot.coe_inj.1 h2

/-- The half-plane inequality of [BG25, Lemma 7.5]: `-X(r) ≤ length` of any directed path from `u 0` to `u r`. -/
theorem sdp_busemann_le_length {ζ : ℕ → Step} (u : ℤ → HalfPlane ζ)
    (U : (↥(Set.univ : Set ℤ)) → ℤ)
    (hU : IsBusemann XDPKind.sdp Set.univ (Set.mem_univ 0) u U)
    (w : ℕ+ → HalfPlane ζ) (hw : Admissible Set.univ u w) (r : ℕ)
    {a b : HalfPlane ζ} (ha : a = u 0) (hb : b = u (r : ℤ)) (p : Path a b) :
    -(U ⟨(r : ℤ), Set.mem_univ _⟩) ≤ (p.length : ℤ) := by
  subst ha hb
  obtain ⟨j, m, n, hm, hn, hmn⟩ :=
    (hU.2 w hw ⟨(r : ℤ), Set.mem_univ _⟩ ⟨0, Set.mem_univ _⟩).exists
  have hm' : XDPKind.fin? XDPKind.sdp (u 0) (w j) = some m := hm
  have hn' : XDPKind.fin? XDPKind.sdp (u (r : ℤ)) (w j) = some n := hn
  have e1 := sdp_fin_spec hm'
  have e2 := sdp_fin_spec hn'
  have hreach : Reachable (u (r : ℤ)) (w j) := by
    by_contra hc
    have := DirectedDistances.sdp_eq_top_iff_not_reachable.2 hc
    rw [e2] at this
    exact ENat.natCast_ne_top _ this
  obtain ⟨q, hq⟩ := DirectedDistances.exists_length_eq_sdp hreach
  rw [e2] at hq
  have hq' : q.length = n := by exact_mod_cast hq
  have hle := DirectedDistances.sdp_le_length (p.comp q)
  rw [e1, Quiver.Path.length_comp, hq'] at hle
  have hle' : m ≤ p.length + n := by exact_mod_cast hle
  have hU0 : U ⟨0, Set.mem_univ _⟩ = 0 := hU.1
  have hmn' : U ⟨0, Set.mem_univ _⟩ - U ⟨(r : ℤ), Set.mem_univ _⟩ = (m : ℤ) - n := hmn
  omega

/-- **Deterministic SDP lower bound** ([BG25, Lemma 7.5]): if `x_r` (`r ≥ 1`) is a vertex of the lower-right
boundary of the cell `M_{0,n}` (i.e. `η_{r-1} ≤ n`) and `a ≤ -X(r)`, then `SDP_{M_{0,n}}(x_0, x_r) ≥ ⌈a⌉`. -/
theorem exists_sdp_pair_of_busemann {ξ : ℤ → Step} (X : (ℤ → Step) → ℤ → ℤ)
    (hO : OscZ ξ)
    (hBξ : BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (hadm : ∀ u : ℤ → HalfPlane (shiftSeq ξ 0),
      (∀ k : ℤ, xk (shiftSeq ξ 0) k = some (hpNat (u k))) →
      Admissible Set.univ u (seqOf (shiftSeq ξ 0) (eastVtx (shiftSeq ξ 0))))
    {n r : ℕ} (hr : 1 ≤ r) (hη : eta (shiftSeq ξ 0) (r - 1) ≤ n) {a : ℝ}
    (h : a ≤ -((X ξ (r : ℤ) : ℤ) : ℝ)) :
    ∃ x y : StageVtx (stage ξ 0 n), x.1 = ((stage ξ 0 n).edge 0).tail ∧
      IsLRHeadVtx (stage ξ 0 n) y.1 ∧
      (((⌈a⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.dist XDPKind.sdp x y := by
  show ∃ x y : StageVtx (stageN (shiftSeq ξ 0) n), x.1 = ((stageN (shiftSeq ξ 0) n).edge 0).tail ∧
      IsLRHeadVtx (stageN (shiftSeq ξ 0) n) y.1 ∧
      (((⌈a⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ XDPKind.dist XDPKind.sdp x y
  set ζ := shiftSeq ξ 0 with hζ
  have hR := hR_of_oscZ hO
  obtain ⟨u, hu, hU⟩ := hBξ
  have hu' : ∀ k : ℤ, xk ζ k = some (hpNat (u k)) := fun k => hu k (Set.mem_univ k)
  have hw := hadm u hu'
  have hg := KState.good_stageN ζ n
  have hwf := hg.inv.wf
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hη' : eta ζ r' ≤ n := by simpa using hη
  have hLR : r' < (stageN ζ n).LR.length := (lt_LRn_iff_eta_le hR r' n).2 hη'
  set e := (stageN ζ n).LR[r'] with he
  have hemem : e ∈ (stageN ζ n).LR := List.getElem_mem hLR
  have helt : e < (stageN ζ n).E.length := hwf.lr_lt e hemem
  have hhead : ((stageN ζ n).edge e).head = hpNat (u ((r' + 1 : ℕ) : ℤ)) := by
    have h1 := (LR_entry_eta hR (r' + 1)).2.1
    have h2 : eastVtx ζ (r' + 1) = some ((stageN ζ n).edge e).head := by
      simp only [eastVtx]
      rw [lrEntry_eq ζ hLR, Option.bind_some]
      exact edgeEnd_head_eq ζ helt
    rw [h2] at h1
    have h3 := xk_pos hR (k := r' + 1) (by omega)
    rw [← h1] at h3
    have h4 := hu' ((r' + 1 : ℕ) : ℤ)
    rw [h3] at h4
    exact Option.some.inj h4
  have hx0 : hpNat (u 0) = 0 := by
    have h1 := hu' 0
    rw [xk_zero, endId_zero_false] at h1
    exact (Option.some.inj h1).symm
  have hnv : 0 < (stageN ζ n).nv := by
    have := hg.inv.nv2
    omega
  have hy : IsLRHeadVtx (stageN ζ n) ((stageN ζ n).edge e).head := ⟨e, hemem, rfl⟩
  let x0 : StageVtx (stageN ζ n) := ⟨0, hnv⟩
  let y0 : StageVtx (stageN ζ n) := ⟨_, IsLRHeadVtx.lt_nv hg hy⟩
  have hx0' : x0.1 = ((stageN ζ n).edge 0).tail := by
    show 0 = _
    rw [root_tail_eq_zero]
  refine ⟨x0, y0, hx0', hy, ?_⟩
  obtain ⟨hreach, k, hk⟩ := lr_head_reachable_root ζ n x0 y0 hx0' hy
  obtain ⟨P, hP⟩ := DirectedDistances.exists_length_eq_sdp hreach
  have hkk : (((DirectedDistances.sdp x0 y0 : ℕ∞)) : WithBot ℕ∞) = (((k : ℕ) : ℕ∞) : WithBot ℕ∞) := hk
  have hkk' := WithBot.coe_inj.1 hkk
  have hPk : P.length = k := by exact_mod_cast hP.trans hkk'
  have hb := sdp_busemann_le_length u (fun k => X ξ k.1) hU _ hw (r' + 1)
    (a := (halfEmb ζ n).obj x0) (b := (halfEmb ζ n).obj y0)
    (show (x0.1 : ℕ) = hpNat (u 0) from hx0.symm)
    (show (y0.1 : ℕ) = hpNat (u ((r' + 1 : ℕ) : ℤ)) from hhead) ((halfEmb ζ n).mapPath P)
  rw [mapPath_length (halfEmb ζ n) P, hPk] at hb
  have hak : a ≤ (k : ℝ) := by
    have : -((X ξ ((r' + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hb
    linarith
  rw [hk]
  have : ⌈a⌉₊ ≤ k := Nat.ceil_le.2 hak
  exact_mod_cast this

end BipolarUniversality.Section7
