# Brief L53b — Lemma 5.3, planar domination (Steps 1 and 2a)

Read `briefs/Lemma53.md` (goal, paper locators L2650–L2864, hard rules) and the committed walk side first:
`Internal/Lemma53/{Reduction,WalkLaws,WalkBound,Domination}.lean`, `Infrastructure/WalkTail/*`. Already proved:
Step 0 (`lemma_5_3_bound_of_tail`), Step 2b (`tail_Nbound V : P_V(n ≤ Nbound) ≤ C/√n`, with
`Nbound = tauUp + urMax` on a one-sided `V.nu` walk), and the conditional helper
`lemma_5_3_bound_of_domination W X hX hBX (hdom : DominationProp W X)` where

```lean
def DominationProp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → W.lawZ.real {ξ | X ξ 1 ≤ -(n : ℤ)} ≤ W.dual.lawN.real {ζ | (n : ℕ∞) ≤ Nbound ζ}
```

Goal: in new files under `Internal/Lemma53/` (namespace `BipolarUniversality.Lemma53`), prove

```lean
theorem domination_of_planar (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) : DominationProp W X

theorem lemma_5_3_bound <same binders> :
    ∃ C : ℝ, ∀ t : ℝ, ‖1 - charFunG W XDPKind.ldp X (t : ℂ)‖ ≤ C * √|t|
```

You may instead prove any other stochastic domination that feeds `tail_Nbound` (or `WalkTail.negProb_le` +
`WalkTail.kolmogorov_skipFree`) if it is easier; the final `lemma_5_3_bound` is what matters.

## Route hints (verify each before relying on it)
1. **Look for a deterministic coupling first.** The paper couples M with its mirror φ(M) and uses the KMSW walk Z′ of
   φ(M_{−∞,∞}) with ν′(i, −j) = ν(j, −i) (`Weights.dual`, `BipolarBusemann/Frozen/Walk/Weights_dual.lean`). Check in
   bipolar-busemann (`Internal/Mirror/*`, `Internal/Infinite/*`, `Internal/KMSW/*`, sealed `lemma_2_13_*`, `lemma_2_14`,
   `lemma_2_15_left/right`, `lemma_2_19_leftmost/rightmost`, `prop_3_3`) whether the region E₀,₁ (edges between the root
   edge and the leftmost paths β₀ᵛ, β₁ᵛ from x₀, x₁ up to coalescence) can be described directly in the ORIGINAL walk —
   e.g. as edges created in a time window around 0 of the bi-infinite encoding, bounded by a backward ladder time plus a
   boundary-length term (Lemma 2.7(1)) — so that #E₀,₁ ≤ N(θξ) for an explicit measurable map θ with
   `W.lawZ.map θ = W.dual.lawN` (time reversal plus coordinate swap is the natural candidate). That turns Step 2a
   into a pointwise inequality plus one measure-preservation lemma, with no map-level coupling.
2. **Step 1** (−X(1) ≤ LDP(x₀, w) ≤ #E₀,₁): the paper's argument uses the leftmost property of β₀ᵛ, β₁ᵛ, geodesic
   coalescence ([BGW26a, Lemma 4.4]) and the first hit w of β₁ᵛ by the geodesic from x₀. Prefer reachability arguments
   (the reach-closed comparison in `Internal/FuncEq/{ReachClosed,Locality,LeftBoundary}.lean`) to Jordan-curve
   arguments; an edge-count bound on any directed path that stays in a region is enough.
3. The canonical-version reduction (`ae_X_eq` in `Internal/FuncEq/Prop46.lean`) handles arbitrary measurable X.

Spend a short first phase deciding the route and state it at the top of your report. If you cannot finish, land a
clean building prefix (e.g. Step 1 alone, or the measure-preservation lemma) and report exact Lean statements of what
remains, and your assessment of what makes the rest hard.

Files: new files only under `Internal/Lemma53/` (do not edit the committed ones; generic map lemmas may go under a new
`Infrastructure/MapAux/`), each ≤ 1500 lines; drafts in `.lake/probes/l53b/`. Another worker writes `Internal/Sec6/`
and `Infrastructure/Sec6Aux/` concurrently — ignore those. Report as hard rule 10 requires.
