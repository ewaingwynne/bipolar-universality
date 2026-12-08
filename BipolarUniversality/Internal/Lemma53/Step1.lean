module

public import BipolarUniversality.Internal.Lemma53.FirstHit
public import BipolarBusemann.Frozen.Anchors.thm_1_6
public import BipolarBusemann.Frozen.Walk.Weights_lawZ

/-!
# Lemma 5.3, Step 1 for the half-plane map `M_{0,∞}`

`APathBound ζ N` says that every directed path of the half-plane quiver `HalfPlane ζ` from `x₀` to a
vertex reachable from `x₁`, all of whose vertices except the last one are not reachable from `x₁`
(`APath`), has at most `N` edges.  `neg_X_le_of_aPathBound`: almost surely, `APathBound (shiftSeq ξ 0) N`
implies `X ξ 1 ≤ -n → n ≤ N` (this is the paper's inequality `|X(1)| ≤ #E_{0,1}` of Step 1, with the first
hit `w` of `β₁ᵛ` replaced by the first vertex reachable from `x₁`; the planar input is the bound
`APathBound` itself).
-/

@[expose] public section

noncomputable section

open MeasureTheory Quiver

namespace BipolarUniversality.Lemma53

open BipolarBusemann

/-- Every `x₁`-avoiding directed path from `x₀` to the descendants of `x₁` has at most `N` edges. -/
def APathBound (ζ : ℕ → Step) (N : ℕ∞) : Prop :=
  ∀ (a a' b : HalfPlane ζ), xk ζ 0 = some (show ℕ from a) → xk ζ 1 = some (show ℕ from a') →
    ∀ q : Path a b, Nonempty (Path a' b) →
      APath (fun v => Nonempty (Path a' v)) q → (q.length : ℕ∞) ≤ N

/-- Step 1 of the proof of Lemma 5.3 (the Busemann bookkeeping). -/
theorem neg_X_le_of_aPathBound (W : Weights) (X : (ℤ → Step) → ℤ → ℤ)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ N : ℕ∞, APathBound (shiftSeq ξ 0) N →
      ∀ n : ℕ, X ξ 1 ≤ -(n : ℤ) → (n : ℕ∞) ≤ N := by
  filter_upwards [hBX, (thm_1_6 W XDPKind.ldp).1] with ξ hB hE N hN n hn
  obtain ⟨u, hu, hI⟩ := hB
  obtain ⟨u', hu', ⟨w, hw⟩, -⟩ := hE
  have huu : u' = u := by
    funext k
    have h1 := hu k (Set.mem_univ k)
    have h2 := hu' k (Set.mem_univ k)
    rw [h1] at h2
    exact (Option.some.inj h2).symm
  subst huu
  have h0 : X ξ 0 = 0 := hI.1
  refine nat_le_of_busemann_aPath hI (Set.mem_univ 1) hw N ?_ n ?_
  · intro b q hb hq
    exact hN (u' 0) (u' 1) b (hu 0 (Set.mem_univ 0)) (hu 1 (Set.mem_univ 1)) q hb hq
  · have : (fun k : (Set.univ : Set ℤ) => X ξ k.1) ⟨0, Set.mem_univ 0⟩ = 0 := h0
    show (n : ℤ) ≤ X ξ 0 - X ξ 1
    omega

end BipolarUniversality.Lemma53
