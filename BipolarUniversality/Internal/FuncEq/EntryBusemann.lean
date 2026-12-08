/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.EntryPlane
public import BipolarBusemann.Internal.Section4.Thm16Main

/-!
# Busemann form of the entry formula (packet P3, part 6)

If `U` is a Busemann function (`IsBusemann X K h0 (xkVtx ζ') U`) of the east boundary family
`x'_k = xkVtx ζ' k` of `M' = M_{τ,∞}` (`ζ' = shiftSeq ξ τ`) whose index set `K` contains
`j + 1, …, j + 1 + ℓ`, then for every admissible sequence `w'` (and the corresponding vertices `w` of
`M_{0,∞}`), eventually in `m`: `XDP(y_J, w_m) = N ∈ ℕ` and
`XDP(x_0, w_m) = opt_{s ≤ ℓ} [ c_s + (N + U(j+1+s) - U(j+1)) ]`, i.e. in Busemann form
`A = XDP(x_0, w) - XDP(y_J, w) = opt_s [ c_s + U(j+1+s) - U(j+1) ]` (with `c_s = ⊥` or `⊤` terms
for the unreachable `u_s`, which drop out of the max / min).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver
  BipolarBusemann.Infrastructure.Walk Filter

theorem dist_of_fin?_eq_some {V : Type*} [Quiver V] {X : XDPKind} {a b : V} {n : ℕ}
    (h : XDPKind.fin? X a b = some n) : XDPKind.dist X a b = (((n : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  classical
  unfold XDPKind.fin? at h
  split_ifs at h with hex
  · have := Option.some.inj h
    rw [← this]; exact hex.choose_spec

/-- The extension of `U : K → ℤ` by `0` outside `K`. -/
def Uext (K : Set ℤ) (U : K → ℤ) (k : ℤ) : ℤ := by
  classical
  exact if h : k ∈ K then U ⟨k, h⟩ else 0

/-- **Busemann form of the entry formula.**  Almost surely, on `E^k_{ij}`, with `n = τ - 1`,
`ℓ = |UR(m_n)|`, `u s` the entry vertices and `c_s = XDP_{M_{0,τ-1}}(x_0, u s)`: if `U` is a Busemann
function of the east boundary family `xkVtx ζ'` of `M_{τ,∞}` on an index set `K ∋ j+1, …, j+1+ℓ`, `w'`
an admissible sequence and `w` a sequence of vertices of `M_{0,∞}` with `w m = w' m` as plane vertices,
then eventually in `m`, `XDP(u 0, w m) = N ∈ ℕ`, `N + U(j+1+s) - U(j+1) ≥ 0` for `s ≤ ℓ`, and
`XDP(x_0, w m) = opt_{s ≤ ℓ} [ c_s + (N + U(j+1+s) - U(j+1)) ]`. -/
theorem ae_entry_busemann (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k i j : ℕ, 1 ≤ k → k ≤ i → ξ ∈ BipolarUniversality.EEvent k i j →
      ∃ n : ℕ, tauNeg ξ = ((n + 1 : ℕ) : ℕ∞) ∧ ∃ u u' : ℕ → ℕ,
        (∀ s ≤ (stageN (shiftSeq ξ 0) n).UR.length,
          u s ∈ entryVtx (shiftSeq ξ 0) n ∧
          xk (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) ((j + 1 + s : ℕ) : ℤ) = some (u' s) ∧
          SamePlaneVtx ξ (n + 1) (u s) (u' s) ∧
          FutureOnlyFrom ξ (n + 1) (planeVtxOf ξ 0 (u s))) ∧
        (∀ c ∈ entryVtx (shiftSeq ξ 0) n, ∃ s ≤ (stageN (shiftSeq ξ 0) n).UR.length, u s = c) ∧
        ∀ (X : XDPKind) (K : Set ℤ) (h0 : (0 : ℤ) ∈ K) (U : K → ℤ),
          IsBusemann X K h0 (xkVtx (shiftSeq ξ ((n + 1 : ℕ) : ℤ))) U →
          (∀ s ≤ (stageN (shiftSeq ξ 0) n).UR.length, ((j + 1 + s : ℕ) : ℤ) ∈ K) →
          ∀ (w' : ℕ+ → HalfPlane (shiftSeq ξ ((n + 1 : ℕ) : ℤ))),
            Admissible K (xkVtx (shiftSeq ξ ((n + 1 : ℕ) : ℤ))) w' →
            ∀ (w : ℕ+ → HalfPlane (shiftSeq ξ 0)),
              (∀ m, SamePlaneVtx ξ (n + 1) (w m) (w' m)) →
              ∀ᶠ m in atTop, ∃ N : ℕ,
                XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (u 0) (w m) =
                    (((N : ℕ) : ℕ∞) : WithBot ℕ∞) ∧
                  (∀ s ≤ (stageN (shiftSeq ξ 0) n).UR.length,
                    0 ≤ (N : ℤ) + (Uext K U ((j + 1 + s : ℕ) : ℤ) - Uext K U ((j + 1 : ℕ) : ℤ))) ∧
                  XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X (hpOf (shiftSeq ξ 0) 0) (w m) =
                    optRange X (stageN (shiftSeq ξ 0) n).UR.length (fun s =>
                      XDPKind.dist (V := PastHP (shiftSeq ξ 0) n) X (hpOf (shiftSeq ξ 0) 0) (u s) +
                        ((((N : ℤ) + (Uext K U ((j + 1 + s : ℕ) : ℤ) -
                          Uext K U ((j + 1 : ℕ) : ℤ))).toNat : ℕ) : ℕ∞)) := by
  filter_upwards [ae_entry_formula W] with ξ hξ k i j hk hki hE
  obtain ⟨n, ht, u, u', P1, P2, Hform⟩ := hξ k i j hk hki hE
  refine ⟨n, ht, u, u', P1, P2, ?_⟩
  intro X K h0 U hB hK w' hadm w hww
  set ℓ := (stageN (shiftSeq ξ 0) n).UR.length with hℓ
  have hev : ∀ s ∈ Finset.range (ℓ + 1), ∀ᶠ m in atTop, ∃ m1 n1 : ℕ,
      XDPKind.fin? (V := HalfPlane (shiftSeq ξ ((n + 1 : ℕ) : ℤ))) X
        (xkVtx (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) ((j + 1 + s : ℕ) : ℤ)) (w' m) = some m1 ∧
      XDPKind.fin? (V := HalfPlane (shiftSeq ξ ((n + 1 : ℕ) : ℤ))) X
        (xkVtx (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) ((j + 1 : ℕ) : ℤ)) (w' m) = some n1 ∧
      Uext K U ((j + 1 + s : ℕ) : ℤ) - Uext K U ((j + 1 : ℕ) : ℤ) = (m1 : ℤ) - n1 := by
    intro s hs
    have hs' : s ≤ ℓ := by simpa [Nat.lt_succ_iff] using hs
    have h1 := hK s hs'
    have h2 := hK 0 (Nat.zero_le _)
    have := hB.2 w' hadm ⟨_, h2⟩ ⟨_, h1⟩
    filter_upwards [this] with m hm
    obtain ⟨m1, n1, e1, e2, e3⟩ := hm
    refine ⟨m1, n1, e1, e2, ?_⟩
    have u1 : Uext K U ((j + 1 + s : ℕ) : ℤ) = U ⟨_, h1⟩ := by simp only [Uext, h1, dite_true]
    have u2 : Uext K U ((j + 1 : ℕ) : ℤ) = U ⟨_, h2⟩ := by simp only [Uext, h2, dite_true]
    rw [u1, u2]; exact e3
  have hall := (Filter.eventually_all_finset (Finset.range (ℓ + 1))).2 hev
  filter_upwards [hall] with m hm
  have hxk : ∀ s ≤ ℓ, xkVtx (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) ((j + 1 + s : ℕ) : ℤ) =
      hpOf (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) (u' s) := fun s hs => by
    show hpOf _ ((xk _ _).getD 0) = _
    rw [(P1 s hs).2.1]; rfl
  obtain ⟨m0, N, e0a, e0b, -⟩ := hm 0 (by simp)
  have hxk0 : xkVtx (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) ((j + 1 : ℕ) : ℤ) =
      hpOf (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) (u' 0) := hxk 0 (Nat.zero_le _)
  have e0b' := e0b
  rw [hxk0] at e0b'
  refine ⟨N, ?_, ?_, ?_⟩
  · have h := half_dist_eq_of_futureOnlyFrom (P1 0 (Nat.zero_le _)).2.2.2
      (P1 0 (Nat.zero_le _)).2.2.1 (hww m) X
    rw [h]
    exact dist_of_fin?_eq_some e0b'
  · intro s hs
    obtain ⟨ms, Ns, ea, eb, ec⟩ := hm s (by simpa [Nat.lt_succ_iff] using hs)
    have hN : Ns = N := Option.some.inj (eb.symm.trans e0b)
    subst hN
    omega
  · rw [Hform X (w m) (w' m) (hww m)]
    unfold optRange
    cases X with
    | ldp =>
      refine Finset.sup_congr rfl fun s hs => ?_
      obtain ⟨ms, Ns, ea, eb, ec⟩ := hm s hs
      have hN : Ns = N := Option.some.inj (eb.symm.trans e0b)
      subst hN
      rw [hxk s (by simpa [Nat.lt_succ_iff] using hs)] at ea
      rw [dist_of_fin?_eq_some ea]
      have hm' : ms = ((Ns : ℤ) + (Uext K U ((j + 1 + s : ℕ) : ℤ) -
        Uext K U ((j + 1 : ℕ) : ℤ))).toNat := by omega
      rw [hm']
    | sdp =>
      refine Finset.inf_congr rfl fun s hs => ?_
      obtain ⟨ms, Ns, ea, eb, ec⟩ := hm s hs
      have hN : Ns = N := Option.some.inj (eb.symm.trans e0b)
      subst hN
      rw [hxk s (by simpa [Nat.lt_succ_iff] using hs)] at ea
      rw [dist_of_fin?_eq_some ea]
      have hm' : ms = ((Ns : ℤ) + (Uext K U ((j + 1 + s : ℕ) : ℤ) -
        Uext K U ((j + 1 : ℕ) : ℤ))).toNat := by omega
      rw [hm']

end BipolarUniversality.FuncEq
end
