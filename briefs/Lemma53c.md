# Brief L53c (Fable) — Lemma 5.3, the planar window bound `hpl`

Read `briefs/Lemma53.md` (paper locators L2650–L2864, Figure 7; hard rules at its end bind you) and
`briefs/Lemma53b.md`. Two Sonnet workers reduced Lemma 5.3 to ONE deterministic planar statement. Everything else is
committed, building and sorry-free in `Internal/Lemma53/` and `Infrastructure/WalkTail/`:

```lean
-- Internal/Lemma53/Assembly.lean
theorem lemma_5_3_bound_of_aPathBound (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (hpl : ∀ᵐ ξ ∂W.lawZ, APathBound (shiftSeq ξ 0) (Nbound (revPsi ξ))) :
    ∃ C : ℝ, ∀ t : ℝ, ‖1 - charFunG W XDPKind.ldp X (t : ℂ)‖ ≤ C * √|t|

-- Internal/Lemma53/Step1.lean
def APathBound (ζ : ℕ → Step) (N : ℕ∞) : Prop :=
  ∀ (a a' b : HalfPlane ζ), xk ζ 0 = some (show ℕ from a) → xk ζ 1 = some (show ℕ from a') →
    ∀ q : Path a b, Nonempty (Path a' b) →
      APath (fun v => Nonempty (Path a' v)) q → (q.length : ℕ∞) ≤ N
```

`revPsi ξ = pastSeq (Psi ξ)` (`Reverse.lean`), `Psi` = bipolar-busemann's sealed mirror coupling
(`Internal/Transport/Coupling.lean`: `coup_law : W.lawZ.map Psi = W.dual.lawZ`; `Internal/Transport/MirrorVtx.lean`:
`ae_mirrorPlaneIso`), `Nbound = tauUp + urMax` (`WalkBound.lean`).

**Goal:** prove `ae_aPathBound (W : Weights) : ∀ᵐ ξ ∂W.lawZ, APathBound (shiftSeq ξ 0) (Nbound (revPsi ξ))`, then
`lemma_5_3_bound` (the exact statement in `briefs/Lemma53.md`) by one application of `lemma_5_3_bound_of_aPathBound`.

You may change the target if a cleaner equivalent exists: any a.s. bound `-X(1) ≤ N'(ξ)` with `W.lawZ.map N'` having
tail ≤ C n^{-1/2} works (the tail machinery is `WalkTail.negProb_le`, `WalkTail.kolmogorov_skipFree`, `tail_Nbound`).
A weaker polynomial tail C n^{-a}, a ∈ (0, 1/2), would also be acceptable mathematically but would require editing
`Internal/Sec5` — report it instead of doing it.

## The previous worker's analysis (verify)
- `A = Desc(x₀) ∖ Desc(x₁)`; a path from x₀ avoiding Desc(x₁) before its last vertex stays in A ∪ {last}. Paper:
  #E₀,₁ ≤ τ′₋ + UR₋, with E′₀,₁ = φ(E₀,₁) = non-missing edges of the window map M′_{s,0} (s = 1 − τ′₋, L′ ≥ 0 on
  [s, 0], L′(s) = L′(0) = 0) plus the UR₋ missing edges of its upper-right boundary; λ′_s and λ′_0 share initial
  vertex x′₀ ([BGW26a, Lemma 2.8]) and λ′_s is the rightmost out-edge of x′₀.
- Hard part: the "window lemma" — under the mirror iso, the image of A has all edges at times in [s, 0] or among the
  first UR edges of the rightmost path. No existing lemma gives it. Nearest tools: busemann `hat_no_past_out`,
  `contain_paths` (BG25 Lemma 5.2), `image_future`/`image_past`, `MirrorSel`, sealed `lemma_2_13_submap`,
  `lemma_2_13_boundaries`, `lemma_2_14`, `lemma_2_19_rightmost`; this project's `Internal/FuncEq/{StageTau,
  LeftBoundary,ReachClosed,Locality}.lean` (stage facts at a stopping time, reach-closed comparison).
- A forward-time route fails (the sweep reveals the region left of β₁ᵛ after τ₁). `HalfPlane ζ` acyclicity is not in
  the library (only `PAcyclic` for the plane quiver) — avoid needing a vertex count; a path-length bound via an
  injective "edge time" labelling into the window is the natural shape.

Think through the cleanest formal route before coding (e.g. a length bound: every edge of such a path has, in the
mirror encoding, a creation time in [s, 0] or is one of the first UR boundary edges, and distinct edges of a path have
distinct labels). Land clean building prefixes; if you cannot finish, report exact Lean statements of what remains.

Files: new files only under `Internal/Lemma53/` (generic map lemmas under a new `Infrastructure/MapAux/`), each
≤ 1500 lines; drafts in `.lake/probes/l53c/`. Another worker writes `Internal/Sec6/` and `Infrastructure/Sec6Aux/`
concurrently — ignore those. Report as hard rule 10 requires.
