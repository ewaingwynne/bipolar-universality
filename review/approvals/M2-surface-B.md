# M2 statement surface, part B (§7 and §8)

Drafted by the orchestrator from `review/plans/section7-design.md` §1 and its adjudication. Probe tree:
`.lake/probes/surfaceB/` (build: `.lake/probes/surfaceB/build.sh $(cat .lake/probes/surfaceB/ORDER)`); all 42 files
elaborate (anchors: `sorry` warnings only) and the joint import of parts A and B has no errors.
Graph nodes, not anchors (adjudication): Lemmas 7.4–7.8 (texts in `section7-design.md` §1.4).

Status key: definitions are approved with the anchors that use them; **Author item** = in the M1–M2 packet.

## `MRight` (definition)

Source: `paper.txt:L540-541`, PDF p. 10. Literal. `n` = number of edges = s(m) (Mnlr convention), `ℓ` = left boundary length.

```lean
/-- `M_r = ⋃_{n,ℓ} M_{n,ℓ,r}` (Definition 1.10): isomorphism classes of finite bipolar-oriented planar maps with
`r` right boundary edges, recorded with their size `n` and left boundary length `ℓ`. -/
def MRight (r : ℕ) : Type := Σ n ℓ : ℕ, Mnlr n ℓ r
```

## `instMeasurableSpaceMRight` (definition)

Source: `paper.txt:L540-560`, PDF p. 10. Literal.

```lean
/-- `M_r` carries the discrete σ-algebra. -/
instance instMeasurableSpaceMRight (r : ℕ) : MeasurableSpace (MRight r) := ⊤
```

## `leftTiltedMass` (definition)

Source: `paper.txt:L544-558`, PDF p. 10. Literal transcription of the numerator of (1.22).

```lean
/-- The unnormalized mass `(ℓ(m)+1) c^{s(m)} ∏ ω_{a,b}^{f_{a,b}(m)}` of (1.22). -/
noncomputable def leftTiltedMass (W : Weights) {r : ℕ} (m : MRight r) : ℝ≥0∞ :=
  ((m.2.1 : ℝ≥0∞) + 1) * W.c ^ m.1 * (weight W.ω m.2.2 : ℝ≥0∞)
```

## `leftTiltedTotal` (definition)

Source: `paper.txt:L556-564`, PDF p. 10. Literal.

```lean
/-- `C̃_r = ∑_{m ∈ M_r} (ℓ(m)+1) c^{s(m)} ∏ ω_{a,b}^{f_{a,b}(m)}`. -/
noncomputable def leftTiltedTotal (W : Weights) (r : ℕ) : ℝ≥0∞ := ∑' m : MRight r, leftTiltedMass W m
```

## `leftTiltedLaw` (definition)

Source: `paper.txt:L540-560`, PDF p. 10. Normalized sum of Diracs; probability-ness is `def_1_10_prob`.

```lean
/-- Definition 1.10: the law (1.22) of the left-tilted Ω-weighted bipolar-oriented planar map with right boundary
length `r`. -/
noncomputable def leftTiltedLaw (W : Weights) (r : ℕ) : Measure (MRight r) :=
  (leftTiltedTotal W r)⁻¹ • Measure.sum fun m => leftTiltedMass W m • Measure.dirac m
```

## `MRightMarked` (definition)

Source: `paper.txt:L4739-4746`, PDF p. 75. Marked vertex recorded by its distance `j ∈ [0,ℓ]` to the sink along the left boundary (bijection with left-boundary vertices; rooted bipolar maps have no automorphisms).

```lean
/-- Pairs `(m, j)`: `m ∈ M_{n,ℓ,r}` and `j ∈ [0, ℓ]`, the distance along the left boundary from the marked vertex
`z` to the sink of `m`. -/
def MRightMarked (r : ℕ) : Type := Σ n ℓ : ℕ, Mnlr n ℓ r × Fin (ℓ + 1)
```

## `instMeasurableSpaceMRightMarked` (definition)

Source: `paper.txt:L4739-4755`, PDF p. 75. Literal.

```lean
/-- Marked maps carry the discrete σ-algebra. -/
instance instMeasurableSpaceMRightMarked (r : ℕ) : MeasurableSpace (MRightMarked r) := ⊤
```

## `uJump` (definition)

Source: `paper.txt:L4722-4728, L4745-4752`, PDF pp. 74-75. `U(j) − U(j−1)`, `U(−1)=0`; frozen `Weights.U`.

```lean
/-- `U(j) - U(j-1)` for `j ∈ ℤ≥0`, with the convention `U(-1) = 0`. -/
noncomputable def uJump (W : Weights) (j : ℕ) : ℝ≥0∞ :=
  if j = 0 then W.U 0 else W.U (j : ℝ≥0) - W.U ((j - 1 : ℕ) : ℝ≥0)
```

## `uTiltedMass` (definition)

Source: `paper.txt:L4745-4752`, PDF p. 75. Literal.

```lean
/-- The unnormalized mass `(U(j) - U(j-1)) c^{s(m)} ∏ ω_{a,b}^{f_{a,b}(m)}` of (7.7). -/
noncomputable def uTiltedMass (W : Weights) {r : ℕ} (p : MRightMarked r) : ℝ≥0∞ :=
  uJump W (p.2.2.2 : ℕ) * W.c ^ p.1 * (weight W.ω p.2.2.1 : ℝ≥0∞)
```

## `uTiltedTotal` (definition)

Source: `paper.txt:L4752-4757`, PDF p. 75. Literal.

```lean
/-- `C_r`, the total unnormalized mass of (7.7). -/
noncomputable def uTiltedTotal (W : Weights) (r : ℕ) : ℝ≥0∞ := ∑' p : MRightMarked r, uTiltedMass W p
```

## `uTiltedLaw` (definition)

Source: `paper.txt:L4739-4757`, PDF p. 75. Literal.

```lean
/-- Definition 7.2: the law (7.7) of `(M(r), z(r))`. -/
noncomputable def uTiltedLaw (W : Weights) (r : ℕ) : Measure (MRightMarked r) :=
  (uTiltedTotal W r)⁻¹ • Measure.sum fun p => uTiltedMass W p • Measure.dirac p
```

## `StageVtx` (definition)

Source: `paper.txt:L614-631`, PDF p. 11. **Author item (S7-Q1):** formal `V(M_{0,n})` = vertex ids `< nv` of the KMSW state `stage ξ 0 n`.

```lean
/-- The vertices `V(M)` of the map encoded by a KMSW state `s`: the ids `v < s.nv`. -/
def StageVtx (s : KState) : Type := {v : ℕ // v < s.nv}
```

## `instQuiverStageVtx` (definition)

Source: `paper.txt:L614-631`, PDF p. 11. **Author item (S7-Q1):** edges of `M_{0,n}` = present (non-missing) edges; missing edges are not edges (Def 3.1).

```lean
/-- The quiver of present (non-missing) directed edges of a KMSW state (`tail → head`). -/
instance instQuiverStageVtx (s : KState) : Quiver (StageVtx s) where
  Hom x y := {e : ℕ // e < s.E.length ∧ (s.edge e).missing = false ∧
    (s.edge e).tail = x.1 ∧ (s.edge e).head = y.1}
```

## `IsLowerBdyVtx` (definition)

Source: `paper.txt:L638-642`, PDF p. 11. **Author item (Cor 1.13 boundary reading, queued):** Def 3.2 reading `LL ∪ LR`.

```lean
/-- `v` is an endpoint of an edge of the lower boundary chains `LL ∪ LR` of the state `s`. -/
def IsLowerBdyVtx (s : KState) (v : ℕ) : Prop :=
  ∃ e ∈ s.LL ++ s.LR, (s.edge e).tail = v ∨ (s.edge e).head = v
```

## `IsUpperBdyVtx` (definition)

Source: `paper.txt:L638-642`, PDF p. 11. **Author item (same):** `UL ∪ UR`.

```lean
/-- `v` is an endpoint of an edge of the upper boundary chains `UL ∪ UR` of the state `s`. -/
def IsUpperBdyVtx (s : KState) (v : ℕ) : Prop :=
  ∃ e ∈ s.UL ++ s.UR, (s.edge e).tail = v ∨ (s.edge e).head = v
```

## `HasOutEdge` (definition)

Source: `paper.txt:L647-648`, PDF p. 11. Literal.

```lean
/-- `v` is the tail of a present (non-missing) edge of `s`. -/
def HasOutEdge (s : KState) (v : ℕ) : Prop :=
  ∃ e < s.E.length, (s.edge e).missing = false ∧ (s.edge e).tail = v
```

## `HasInEdge` (definition)

Source: `paper.txt:L650-651`, PDF p. 11. Literal.

```lean
/-- `v` is the head of a present (non-missing) edge of `s`. -/
def HasInEdge (s : KState) (v : ℕ) : Prop :=
  ∃ e < s.E.length, (s.edge e).missing = false ∧ (s.edge e).head = v
```

## `IsLRHeadVtx` (definition)

Source: `paper.txt:L653-654`, PDF p. 11. Right of the root edge = heads of `LR` (which starts with the root edge and consists of present edges, frozen `KState.wf`), so `x_1, x_2, …`; bullet 3 is not vacuous (every such `y` is reachable from `x_0`).

```lean
/-- `v` is the head of an edge of the lower-right boundary chain `LR` of `s`. -/
def IsLRHeadVtx (s : KState) (v : ℕ) : Prop :=
  ∃ e ∈ s.LR, (s.edge e).head = v
```

## `IsRightBdyVtx` (definition)

Source: `paper.txt:L577-580`, PDF p. 10. Same dart convention as the frozen `rightLen` (present backward darts on the outer face).

```lean
/-- `v` is an endpoint of a right boundary edge of `M` (a present backward dart on the external face). -/
def IsRightBdyVtx {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (v : MapVertex M) : Prop :=
  ∃ d : Fin N, M.IsOuter d ∧ ¬ M.missing d ∧ ¬ M.tail d ∧
    (dartTailVertex M d = v ∨ dartHeadVertex M d = v)
```

## `DiagWeights` (definition)

Source: `paper.txt:L879-884`, PDF p. 15. **Author item (S7-Q7):** new structure for `Ω⁰`: (1.3), (1.4) verbatim from the frozen `Weights`, `diag` instead of `nonDiag` ((1.5) fails). Non-vacuity witness: `ω⁰_{2,2}=1` (simple random walk).

```lean
/-- Weights `Ω⁰` with `ω⁰_{a,b} = 0` for `a ≠ b`, satisfying (1.3) and (1.4). -/
structure DiagWeights where
  ω : ℕ+ → ℕ+ → ℝ≥0
  η : ℝ
  η_pos : 0 < η
  diag : ∀ a b : ℕ+, a ≠ b → ω a b = 0
  sum_left : ∑' p : ℕ+ × ℕ+, (((p.1 : ℕ) - 1 : ℕ) : ℝ≥0∞) * (ω p.1 p.2 : ℝ≥0∞) = 1
  sum_right : ∑' p : ℕ+ × ℕ+, (((p.2 : ℕ) - 1 : ℕ) : ℝ≥0∞) * (ω p.1 p.2 : ℝ≥0∞) = 1
  moment : ∑' p : ℕ+ × ℕ+,
      (((p.1 : ℕ) : ℝ≥0∞) ^ (2 + η) + ((p.2 : ℕ) : ℝ≥0∞) ^ (2 + η)) * (ω p.1 p.2 : ℝ≥0∞) < ⊤
```

## `DiagWeights_c` (definition)

Source: `paper.txt:L886-894`, PDF p. 15. Literal.

```lean
/-- `c = (1 + ∑_{a,b} ω⁰_{a,b})⁻¹`. -/
noncomputable def DiagWeights.c (D : DiagWeights) : ℝ≥0∞ := (1 + ∑' p : ℕ+ × ℕ+, (D.ω p.1 p.2 : ℝ≥0∞))⁻¹
```

## `DiagWeights_nuMass` (definition)

Source: `paper.txt:L886-894`, PDF p. 15. Literal.

```lean
/-- The masses of `ν⁰` on the step set `I`. -/
noncomputable def DiagWeights.nuMass (D : DiagWeights) : Step → ℝ≥0∞
  | .east => D.c
  | .face x y => D.c * (D.ω y.succPNat x.succPNat : ℝ≥0∞)
```

## `DiagWeights_nu` (definition)

Source: `paper.txt:L886-894`, PDF p. 15. Literal.

```lean
/-- The step distribution `ν⁰` on `I`, as a sum of Dirac masses. -/
noncomputable def DiagWeights.nu (D : DiagWeights) : Measure Step :=
  Measure.sum fun s => D.nuMass s • Measure.dirac s
```

## `instIsProbabilityMeasureDiagNu` (definition)

Source: `paper.txt:L886-894`, PDF p. 15. Proved (copy of the frozen `instIsProbabilityMeasureNu` proof).

```lean
/-- `ν⁰` is a probability measure. -/
instance instIsProbabilityMeasureDiagNu (D : DiagWeights) : IsProbabilityMeasure D.nu where
  measure_univ := by
    have hS : (∑' p : ℕ+ × ℕ+, (D.ω p.1 p.2 : ℝ≥0∞)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top D.moment.ne ?_
      refine tsum_le_tsum fun p => ?_
      have h1 : (1 : ℝ≥0∞) ≤ ((p.1 : ℕ) : ℝ≥0∞) ^ (2 + D.η) := by
        refine ENNReal.one_le_rpow ?_ (by linarith [D.η_pos])
        exact_mod_cast p.1.pos
      have h2 : (1 : ℝ≥0∞) ≤ ((p.2 : ℕ) : ℝ≥0∞) ^ (2 + D.η) := by
        refine ENNReal.one_le_rpow ?_ (by linarith [D.η_pos])
        exact_mod_cast p.2.pos
      calc (D.ω p.1 p.2 : ℝ≥0∞) = 1 * (D.ω p.1 p.2 : ℝ≥0∞) := (one_mul _).symm
        _ ≤ 1 * (D.ω p.1 p.2 : ℝ≥0∞) + 1 * (D.ω p.1 p.2 : ℝ≥0∞) := le_self_add
        _ ≤ _ := by rw [← add_mul]; gcongr
    have hsum : ∑' s : Step, D.nuMass s = 1 := by
      let e : Unit ⊕ (ℕ × ℕ) ≃ Step :=
        { toFun := fun o => o.elim (fun _ => .east) fun p => .face p.1 p.2
          invFun := fun s => match s with | .east => Sum.inl Unit.unit | .face x y => Sum.inr (x, y)
          left_inv := by rintro (_ | ⟨x, y⟩) <;> rfl
          right_inv := by rintro (_ | ⟨x, y⟩) <;> rfl }
      let eqv : ℕ × ℕ ≃ ℕ+ × ℕ+ :=
        (Equiv.prodComm ℕ ℕ).trans (Equiv.prodCongr Equiv.pnatEquivNat.symm Equiv.pnatEquivNat.symm)
      rw [← e.tsum_eq, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
      have h1 : ∑' p : ℕ × ℕ, D.nuMass (e (Sum.inr p)) = D.c * ∑' p : ℕ+ × ℕ+, (D.ω p.1 p.2 : ℝ≥0∞) := by
        rw [← eqv.tsum_eq, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun p => ?_
        rfl
      rw [h1]
      have h0 : ∑' i : Unit, D.nuMass (e (Sum.inl i)) = D.c := by
        rw [tsum_fintype]; simp [e, DiagWeights.nuMass]
      rw [h0]
      have hne : (1 + ∑' p : ℕ+ × ℕ+, (D.ω p.1 p.2 : ℝ≥0∞)) ≠ ⊤ := by simpa using hS
      calc D.c + D.c * ∑' p : ℕ+ × ℕ+, (D.ω p.1 p.2 : ℝ≥0∞)
          = D.c * (1 + ∑' p : ℕ+ × ℕ+, (D.ω p.1 p.2 : ℝ≥0∞)) := by rw [mul_add, mul_one]
        _ = 1 := ENNReal.inv_mul_cancel (by simp) hne
    unfold DiagWeights.nu
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simpa using hsum
```

## `DiagWeights_lawZ` (definition)

Source: `paper.txt:L896-899`, PDF p. 15. Literal.

```lean
/-- The law of the two-sided i.i.d. increment sequence with step law `ν⁰`. -/
noncomputable def DiagWeights.lawZ (D : DiagWeights) : Measure (ℤ → Step) :=
  Measure.infinitePi fun _ => D.nu
```

## `instIsProbabilityMeasureDiagLawZ` (definition)

Source: `paper.txt:L896-899`, PDF p. 15. Literal.

```lean
/-- The law of `Z⁰` is a probability measure. -/
instance instIsProbabilityMeasureDiagLawZ (D : DiagWeights) : IsProbabilityMeasure D.lawZ := by
  unfold DiagWeights.lawZ; infer_instance
```

## `DiagWeights_sigmaL` (definition)

Source: `paper.txt:L939-942`, PDF p. 15. **Author item (S7-Q8):** `σ_{L⁰}` = standard deviation of the first step coordinate under `ν⁰` ((1.7)).

```lean
/-- `σ_{L⁰} = √Var(L⁰(1))`, the standard deviation of the first coordinate of a `ν⁰`-distributed step. -/
noncomputable def DiagWeights.sigmaL (D : DiagWeights) : ℝ :=
  Real.sqrt (variance (fun s : Step => ((s.vec.1 : ℤ) : ℝ)) D.nu)
```

## `diamL` (definition)

Source: `paper.txt:L914-931`, PDF p. 15. Literal.

```lean
/-- `diam_L`: the supremum of `LDP(x,y)` over all pairs of vertices of the stage map. -/
noncomputable def diamL (s : KState) : WithBot ℕ∞ :=
  ⨆ x : StageVtx s, ⨆ y : StageVtx s, XDPKind.ldp.dist x y
```

## `diamS` (definition)

Source: `paper.txt:L917-931`, PDF p. 15. Sup of the finite SDP values, in `ℕ∞` (`0` if none).

```lean
/-- `diam_S`: the supremum of the finite values `SDP(x,y)` over pairs of vertices of the stage map. -/
noncomputable def diamS (s : KState) : ℕ∞ :=
  ⨆ x : StageVtx s, ⨆ y : StageVtx s, ⨆ _ : XDPKind.sdp.dist x y ≠ ⊤, (XDPKind.sdp.dist x y).unbotD 0
```

## `drawupMax` (definition)

Source: `paper.txt:L5058-5062`, PDF p. 79. Literal `D_n`.

```lean
/-- `D_n = max_{t ≤ n} (L⁰(t) - min_{u ≤ t} L⁰(u))`. -/
noncomputable def drawupMax (ξ : ℤ → Step) (n : ℕ) : ℤ :=
  (Finset.range (n + 1)).sup' ⟨0, by simp⟩ fun t =>
    (Zwalk ξ t).1 - (Finset.range (t + 1)).inf' ⟨0, by simp⟩ fun u => (Zwalk ξ u).1
```

## `maxDrawup` (definition)

Source: `paper.txt:L936-942`, PDF p. 15. Maximal drawup on `[0,1]` (E-2).

```lean
/-- `sup_{t ∈ [0,1]} (f(t) - inf_{s ∈ [0,t]} f(s))` for a continuous path `f`. -/
noncomputable def maxDrawup (f : ContPath) : ℝ :=
  ⨆ t : Set.Icc (0 : ℝ≥0) 1, (f.1 t - ⨅ s : Set.Icc (0 : ℝ≥0) t, f.1 s)
```

## `def_1_10_wellDefined` (anchor)

Source: `paper.txt:L556-564`, PDF p. 10. Positivity and finiteness of `C̃_r`. Positivity holds for every `Ω` (the `r`-edge path has weight 1), so footnote 9 needs no extra hypothesis.

```lean
/-- Definition 1.10 is well defined: `0 < C̃_r < ∞` for every `r ≥ 1`. -/
theorem def_1_10_wellDefined (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    0 < leftTiltedTotal W r ∧ leftTiltedTotal W r < ⊤ := by
  sorry
```

## `def_1_10_prob` (anchor)

Source: `paper.txt:L540-564`, PDF p. 10. Literal.

```lean
/-- The law (1.22) is a probability measure on `M_r` for every `r ≥ 1`. -/
theorem def_1_10_prob (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    IsProbabilityMeasure (leftTiltedLaw W r) := by
  sorry
```

## `def_7_2_wellDefined` (anchor)

Source: `paper.txt:L4752-4764`, PDF p. 75. Literal.

```lean
/-- Definition 7.2 is well defined: `0 < C_r < ∞` for every `r ≥ 1`. -/
theorem def_7_2_wellDefined (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    0 < uTiltedTotal W r ∧ uTiltedTotal W r < ⊤ := by
  sorry
```

## `lemma_7_1_integrable` (anchor)

Source: `paper.txt:L4646-4674`, PDF p. 73. (7.4) only; (7.3) is the sealed `BipolarBusemann.lemma_2_18` (the paper says so).

```lean
/-- Lemma 7.1 (7.4): `E[L(τ) + 1 | E] < ∞`. -/
theorem lemma_7_1_integrable (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    ∫⁻ ξ, (((Zwalk ξ (tauR r ξ).toNat).1 + 1).toNat : ℝ≥0∞)
      ∂(cond W.lawZ (eventR r)) < ⊤ := by
  sorry
```

## `cor_1_12` (anchor)

Source: `paper.txt:L632-637`, PDF p. 11. Literal; `sup` bounds turned into `∃`/`∀` over pairs with `⌈·⌉`/`⌊·⌋` (exact because LDP is integer valued or ±∞).

```lean
/-- Corollary 1.12. -/
theorem cor_1_12 (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n →
      1 - δ ≤ W.lawZ.real {ξ : ℤ → Step |
        (∃ x y : StageVtx (stage ξ 0 n),
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dL (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.ldp.dist x y) ∧
        (∀ x y : StageVtx (stage ξ 0 n),
          XDPKind.ldp.dist x y ≤
            (((⌊C * (n : ℝ) ^ (1 / dL (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞))} := by
  sorry
```

## `cor_1_13` (anchor)

Source: `paper.txt:L644-654`, PDF p. 11. Joint form (AUTO-12); boundary reading pending author. `x_0` = tail of edge record 0 (the root edge).

```lean
/-- Corollary 1.13. -/
theorem cor_1_13 (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n →
      1 - δ ≤ W.lawZ.real {ξ : ℤ → Step |
        (∀ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 →
          HasOutEdge (stage ξ 0 n) x.1 →
          ∃ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 ∧
            XDPKind.sdp.dist x y ≤
              (((⌊C * (n : ℝ) ^ (1 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)) ∧
        (∀ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 →
          HasInEdge (stage ξ 0 n) y.1 →
          ∃ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 ∧
            XDPKind.sdp.dist x y ≤
              (((⌊C * (n : ℝ) ^ (1 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)) ∧
        (∃ x y : StageVtx (stage ξ 0 n), x.1 = ((stage ξ 0 n).edge 0).tail ∧
          IsLRHeadVtx (stage ξ 0 n) y.1 ∧
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.sdp.dist x y)} := by
  sorry
```

## `cor_1_11` (anchor)

Source: `paper.txt:L567-580`, PDF p. 10. Joint form (AUTO-12); `LDP/SDP(Source,Sink)` via frozen `geodLen?`; bullet 3 over every representative (AUTO-12).

```lean
/-- Corollary 1.11. -/
theorem cor_1_11 (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ r : ℕ, 1 ≤ r →
      1 - δ ≤ (leftTiltedLaw W r).real {m : MRight r |
        (∃ h : ℕ, geodLen? XDPKind.ldp m.2.2 = some h ∧
          C⁻¹ * (r : ℝ) ^ (2 / dL (gammaOf W)) ≤ h ∧ (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dL (gammaOf W))) ∧
        (∃ h : ℕ, geodLen? XDPKind.sdp m.2.2 = some h ∧
          (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dS (gammaOf W))) ∧
        (∀ M : Rep m.1 m.2.1 r, Quotient.mk (isoSetoid m.1 m.2.1 r) M = m.2.2 →
          ∃ s y : MapVertex M.1, IsSourceV M.1 s ∧ IsRightBdyVtx M.1 y ∧
            (((⌈C⁻¹ * (r : ℝ) ^ (2 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
              XDPKind.sdp.dist s y)} := by
  sorry
```

## `cor_7_3` (anchor)

Source: `paper.txt:L4783-4797`, PDF p. 75. Same as Cor 1.11 under the law of Def 7.2.

```lean
/-- Corollary 7.3. -/
theorem cor_7_3 (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ r : ℕ, 1 ≤ r →
      1 - δ ≤ (uTiltedLaw W r).real {m : MRightMarked r |
        (∃ h : ℕ, geodLen? XDPKind.ldp m.2.2.1 = some h ∧
          C⁻¹ * (r : ℝ) ^ (2 / dL (gammaOf W)) ≤ h ∧ (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dL (gammaOf W))) ∧
        (∃ h : ℕ, geodLen? XDPKind.sdp m.2.2.1 = some h ∧
          (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dS (gammaOf W))) ∧
        (∀ M : Rep m.1 m.2.1 r, Quotient.mk (isoSetoid m.1 m.2.1 r) M = m.2.2.1 →
          ∃ s y : MapVertex M.1, IsSourceV M.1 s ∧ IsRightBdyVtx M.1 y ∧
            (((⌈C⁻¹ * (r : ℝ) ^ (2 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
              XDPKind.sdp.dist s y)} := by
  sorry
```

## `lemma_8_1` (anchor)

Source: `paper.txt:L5034-5037`, PDF p. 78. Literal, on the frozen infinite map `Vtx ξ` under `D.lawZ`.

```lean
/-- Lemma 8.1. -/
theorem lemma_8_1 (D : DiagWeights) :
    ∀ᵐ ξ ∂D.lawZ, ∀ (x y : Vtx ξ) (p q : Quiver.Path x y), p.length = q.length := by
  sorry
```

## `lemma_8_2` (anchor)

Source: `paper.txt:L5058-5066`, PDF p. 79. Literal (8.1), all `n ≥ 0`.

```lean
/-- Lemma 8.2. -/
theorem lemma_8_2 (D : DiagWeights) :
    ∀ᵐ ξ ∂D.lawZ, ∀ n : ℕ,
      diamL (stage ξ 0 n) = (((1 + drawupMax ξ n).toNat : ℕ∞) : WithBot ℕ∞) ∧
      diamS (stage ξ 0 n) = ((1 + drawupMax ξ n).toNat : ℕ∞) := by
  sorry
```

## `prop_1_14` (anchor)

Source: `paper.txt:L911-942`, PDF p. 15. **Author item (S7-Q8):** convergence in distribution of both ratios to `σ_{L⁰} · maxDrawup(B)`, `B` = coordinate process of the dependency's Wiener measure.

```lean
/-- Proposition 1.14. -/
theorem prop_1_14 (D : DiagWeights) :
    TendstoInDistribution
        (fun (n : ℕ) (ξ : ℤ → Step) =>
          (((diamL (stage ξ 0 n)).unbotD 0 : ℕ∞).toNat : ℝ) / Real.sqrt n)
        atTop (fun f : ContPath => D.sigmaL * maxDrawup f) (fun _ => D.lawZ) wienerMeasure ∧
      TendstoInDistribution
        (fun (n : ℕ) (ξ : ℤ → Step) => ((diamS (stage ξ 0 n)).toNat : ℝ) / Real.sqrt n)
        atTop (fun f : ContPath => D.sigmaL * maxDrawup f) (fun _ => D.lawZ) wienerMeasure := by
  sorry
```
