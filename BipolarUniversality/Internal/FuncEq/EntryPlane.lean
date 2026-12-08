/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.EntryIdent

/-!
# The entry formula for `XDP(x_0, w)` at plane level (packet P3, part 5)

Almost surely, on `E^k_{ij}` (with `n = τ - 1`, `ζ = shiftSeq ξ 0`), let `ℓ = |UR(m_{τ-1})|` (finite)
and `u_s = (urV m_{τ-1})[s]`, `0 ≤ s ≤ ℓ`.  Then

* `u_s` is the vertex `x'_{j+1+s}` of `M_{τ,∞}` (`SamePlaneVtx`), every arrow of `M_{0,∞}` leaving a
  vertex reachable from `u_s` has time `≥ τ` (`FutureOnlyFrom`), and every directed path from `x_0` to
  a vertex of `M_{τ,∞}` enters it through some `u_s` (`half_dist_eq_entryOpt`);
* for every vertex `w` of `M_{0,∞}` that is a vertex `w'` of `M_{τ,∞}`
  `XDP_{M_{0,∞}}(x_0, w) = opt_{0 ≤ s ≤ ℓ} [ c_s + XDP_{M_{τ,∞}}(x'_{j+1+s}, w') ]`,
  `c_s = XDP_{M_{0,τ-1}}(x_0, u_s)` (distance in `PastHP ζ n`, a function of the first `n` steps).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver
  BipolarBusemann.Infrastructure.Walk

/-- `opt = max` (LDP) / `min` (SDP) over `s ∈ {0, …, ℓ}`. -/
def optRange (X : XDPKind) (ℓ : ℕ) (f : ℕ → WithBot ℕ∞) : WithBot ℕ∞ :=
  match X with
  | .ldp => (Finset.range (ℓ + 1)).sup f
  | .sdp => (Finset.range (ℓ + 1)).inf f

theorem entryOpt_image (X : XDPKind) (u : ℕ → ℕ) (ℓ : ℕ) (g : ℕ → WithBot ℕ∞) :
    entryOpt X (((Finset.range (ℓ + 1)).image u : Finset ℕ)) g = optRange X ℓ (fun s => g (u s)) := by
  cases X <;> simp [entryOpt, optRange, Finset.sup_image, Finset.inf_image, Function.comp_def]

/-- **The entry formula (plane level).**  Almost surely, on `E^k_{ij}` there are `n` (`τ = n + 1`) and
sequences `u, u'` with `ℓ := |UR(m_n)|` such that, for `0 ≤ s ≤ ℓ`: `u s ∈ urV m_n` is the vertex
`u' s = x'_{j+1+s}` of `M_{τ,∞}` (`xk (shiftSeq ξ τ) (j+1+s)`), the plane vertices agree, locality holds
from `u s`; every vertex of `urV m_n` is some `u s`; and for every vertex `w` of `M_{0,∞}` that is a
vertex `w'` of `M_{τ,∞}`,
`XDP(x_0, w) = opt_{s ≤ ℓ} [ XDP_{M_{0,τ-1}}(x_0, u s) + XDP_{M_{τ,∞}}(u' s, w') ]`. -/
theorem ae_entry_formula (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k i j : ℕ, 1 ≤ k → k ≤ i → ξ ∈ BipolarUniversality.EEvent k i j →
      ∃ n : ℕ, tauNeg ξ = ((n + 1 : ℕ) : ℕ∞) ∧ ∃ u u' : ℕ → ℕ,
        (∀ s ≤ (stageN (shiftSeq ξ 0) n).UR.length,
          u s ∈ entryVtx (shiftSeq ξ 0) n ∧
          xk (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) ((j + 1 + s : ℕ) : ℤ) = some (u' s) ∧
          SamePlaneVtx ξ (n + 1) (u s) (u' s) ∧
          FutureOnlyFrom ξ (n + 1) (planeVtxOf ξ 0 (u s))) ∧
        (∀ c ∈ entryVtx (shiftSeq ξ 0) n, ∃ s ≤ (stageN (shiftSeq ξ 0) n).UR.length, u s = c) ∧
        ∀ (X : XDPKind) (w : HalfPlane (shiftSeq ξ 0)) (w' : HalfPlane (shiftSeq ξ ((n + 1 : ℕ) : ℤ))),
          SamePlaneVtx ξ (n + 1) w w' →
          XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (hpOf (shiftSeq ξ 0) 0) w =
            optRange X (stageN (shiftSeq ξ 0) n).UR.length (fun s =>
              XDPKind.dist (V := PastHP (shiftSeq ξ 0) n) X (hpOf (shiftSeq ξ 0) 0) (u s) +
                XDPKind.dist (V := HalfPlane (shiftSeq ξ ((n + 1 : ℕ) : ℤ))) X (u' s) w') := by
  filter_upwards [ae_stageTau W] with ξ ⟨hL, hR, hE⟩ k i j hk hki hξ
  obtain ⟨n, hpos, hLn, hz, ht⟩ := hE k i j hk hki hξ
  have hR' := hR_shiftN hR (n + 1)
  have heta : ∀ q, eta (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) q = eta (shiftN (n + 1) (shiftSeq ξ 0)) q := by
    intro q; rw [shiftSeq_natCast]
  set ζ := shiftSeq ξ 0 with hζ
  set ℓ := (stageN ζ n).UR.length with hℓ
  have P1 : ∀ s ≤ ℓ,
      endId ζ ((n + 1) + eta (shiftN (n + 1) ζ) (j + 1 + s)) false ∈ entryVtx ζ n ∧
      xk (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) ((j + 1 + s : ℕ) : ℤ) =
        some (endId (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) (eta (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) (j + 1 + s)) false) ∧
      SamePlaneVtx ξ (n + 1) (endId ζ ((n + 1) + eta (shiftN (n + 1) ζ) (j + 1 + s)) false)
        (endId (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) (eta (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) (j + 1 + s)) false) ∧
      FutureOnlyFrom ξ (n + 1) (planeVtxOf ξ 0
        (endId ζ ((n + 1) + eta (shiftN (n + 1) ζ) (j + 1 + s)) false)) := by
    intro s hs
    have hg := entry_getElem?_eq_endId (j := j) hz hR hs
    have hmem : endId ζ ((n + 1) + eta (shiftN (n + 1) ζ) (j + 1 + s)) false ∈ entryVtx ζ n :=
      List.mem_of_getElem? hg
    have hsame : SamePlaneVtx ξ (n + 1) (endId ζ ((n + 1) + eta (shiftN (n + 1) ζ) (j + 1 + s)) false)
        (endId (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) (eta (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) (j + 1 + s)) false) := by
      refine ⟨⟨_, false, rfl⟩, ⟨_, false, rfl⟩, ?_⟩
      rw [planeVtxOf_endId, planeVtxOf_endId, heta]
      congr 2
      push_cast; ring
    refine ⟨hmem, ?_, hsame, ?_⟩
    · rw [shiftSeq_natCast]
      have := xk_pos hR' (k := j + 1 + s) (by omega)
      rw [this]
    · exact futureOnlyFrom_of_contain hsame.1 fun c d hc e =>
        futureOnly_of_urV hk hki hpos hLn hz hmem hc.some e
  have P2 : ∀ c ∈ entryVtx ζ n, ∃ s ≤ ℓ,
      endId ζ ((n + 1) + eta (shiftN (n + 1) ζ) (j + 1 + s)) false = c := by
    intro c hc
    obtain ⟨s, hs⟩ := List.mem_iff_getElem?.mp hc
    have hlen : s < (entryVtx ζ n).length := (List.getElem?_eq_some_iff.mp hs).1
    have hlen' : s ≤ ℓ := by
      have : (entryVtx ζ n).length = ℓ + 1 := by
        simp [entryVtx, KState.urV, hℓ]
      omega
    have hg := entry_getElem?_eq_endId (j := j) hz hR hlen'
    refine ⟨s, hlen', ?_⟩
    have : some c = some (endId ζ ((n + 1) + eta (shiftN (n + 1) ζ) (j + 1 + s)) false) :=
      hs.symm.trans hg
    exact (Option.some.inj this).symm
  refine ⟨n, ht, fun s => endId ζ ((n + 1) + eta (shiftN (n + 1) ζ) (j + 1 + s)) false,
    fun s => endId (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) (eta (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) (j + 1 + s)) false,
    P1, P2, ?_⟩
  intro X w w' hww'
  have hw : ∃ (b : ℕ) (σ : Bool), n + 1 ≤ b ∧ endId ζ b σ = w := by
    obtain ⟨b, σ, hb⟩ := hww'.2.1
    obtain ⟨a, σ', ha⟩ := hww'.1
    have h3 := hww'.2.2
    rw [← hb, ← ha, planeVtxOf_endId, planeVtxOf_endId] at h3
    have h4 : ((n + 1 : ℕ) : ℤ) + (b : ℤ) = 0 + ((n + 1 + b : ℕ) : ℤ) := by push_cast; ring
    rw [h4] at h3
    have h5 := (quot_eq_iff_endId ξ 0 (n + 1 + b) a σ σ').1 h3
    exact ⟨n + 1 + b, σ, by omega, h5.trans ha⟩
  rw [half_dist_eq_entryOpt hk hki hpos hLn hz X hw]
  have hfin : ((entryVtx ζ n).toFinset : Finset (HalfPlane ζ)) =
      ((Finset.range (ℓ + 1)).image (fun s => endId ζ ((n + 1) + eta (shiftN (n + 1) ζ) (j + 1 + s)) false) :
        Finset ℕ) := by
    ext c
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hc
      obtain ⟨s, hs, h⟩ := P2 c hc
      exact ⟨s, by omega, h⟩
    · rintro ⟨s, hs, rfl⟩
      exact (P1 s (by omega)).1
  rw [hfin]
  refine (entryOpt_image X (fun s => endId ζ ((n + 1) + eta (shiftN (n + 1) ζ) (j + 1 + s)) false) ℓ
    (fun c : ℕ => XDPKind.dist (V := PastHP ζ n) X (hpOf ζ 0) c +
      XDPKind.dist (V := HalfPlane ζ) X c w)).trans ?_
  unfold optRange
  cases X with
  | ldp =>
    refine Finset.sup_congr rfl fun s hs => ?_
    obtain ⟨-, -, hsame, hfo⟩ := P1 s (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hs)
    simp only
    rw [half_dist_eq_of_futureOnlyFrom hfo hsame hww' XDPKind.ldp]
  | sdp =>
    refine Finset.inf_congr rfl fun s hs => ?_
    obtain ⟨-, -, hsame, hfo⟩ := P1 s (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hs)
    simp only
    rw [half_dist_eq_of_futureOnlyFrom hfo hsame hww' XDPKind.sdp]

end BipolarUniversality.FuncEq
end
