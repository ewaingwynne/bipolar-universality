# Design: [BGW26b] section 7 (Cors 1.11-1.13, Lemma 7.1, Def 7.2, Cor 7.3, Lemmas 7.4-7.8) and section 8 (Prop 1.14)

Brief D-D. Design spike only; no production Lean. All statement candidates below were elaborated
(`sorry` bodies, warnings only) with `lake env lean` in `.lake/probes/s7/` against the pinned Mathlib,
`bipolarbusemann` and DLQG1 (`GeneralEndpointGeodesic` only). The probes carry stand-in copies of the draft
fclt-design defs `rhoOfGamma`, `dL`, `dS`, `gammaOf` (see Section 1.0); they are not repeated below.
Sources: `source/paper.txt` L4590-5060 (section 7), L5040-5200 (section 8) and PDF pp. 10-11, 15, 72-81;
`review/source-audit/S4.md` (cited as S4; G1-G17, P1-P11, Q1-Q6, T1-T8); `review/M0-survey-busemann-api.md`;
`ERRATA.md` (E-1, E-2, AUTO-8/9); DLQG1 `Paper/Section7`, `PaperProofs/Section7*`, `KMSW/StageReversalPhi.lean`.

Contents: 0 decisions in one page; 1 statement candidates; 2 routes; 3 inputs from Thm 1.6/1.9 and Prop 1.7;
4 packets; 5 risks and author questions.

## 0. Decisions in one page

1. **Carrier.** Everything is stated on the Busemann carriers: `Weights`, `Step`, `W.lawZ`, `stage ξ 0 n`,
   `stageN ζ k`, `KState`, `Mnlr`/`Rep`/`weight`/`geodLen?`, `XDPKind.{ldp,sdp}.dist` on a `Quiver`. Nothing
   from `BipolarBusemann/Frozen` is redefined. New global names are only: `MRight`, `MRightMarked`,
   `leftTilted*`, `uTilted*`, `uJump`, `StageVtx` (+ quiver instance), the boundary predicates, `hatTauR`,
   `HatPairIs`, `ulVtx`, `zHatIdx`, `DiagWeights` and section-8 names.
2. **Cell M_{0,n} as a quiver.** A type synonym `StageVtx s := {v // v < s.nv}` with
   `instQuiverStageVtx` (non-missing edges of the `KState`). It is a synonym so no global `Quiver ℕ` instance
   is created. This is the object on which `XDPKind.dist` is evaluated; no new distance is defined.
   Missing edges are not quiver edges (matches `M_{0,n}` of the paper: missing edges are not edges).
3. **Cor 1.13 boundary reading** (next-packet-pending): bullets 1 and 2 carry the qualifier "has an outgoing
   (incoming) non-missing edge" (`HasOutEdge`/`HasInEdge`). The lower boundary is `LL ++ LR` and the upper
   boundary `UL ++ UR`, vertices read as endpoints of those edges.
4. **Def 1.10 as a measure on `MRight r = Σ n ℓ, Mnlr n ℓ r`** with the discrete sigma-algebra and a
   `Measure.sum` of weighted Diracs. Well-definedness (positive and finite total mass) is stated separately as
   `def_1_10_wellDefined`; the probability instance as `def_1_10_prob`.
5. **Cor 1.11 and Cor 7.3 are stated jointly** (three bullets, one `δ`, one `C`), as the paper does; the
   source-facing statement is a single `∃ C, 1 < C ∧ ∀ r ≥ 1, 1 - δ ≤ law.real {...}`. The map-level events
   are evaluated on the class `m.2.2 : Mnlr n ℓ r` through `geodLen?` (bullets 1, 2) and through every
   representative `Rep` (bullet 3, which needs vertices) so that the statement does not choose a representative.
6. **Lemma 7.4 is stated at the quadrant-walk level** (`IsQuadrantLaw W 0 μ`, `stageN ζ k`, `endId`,
   `leftBdyVtx`), no `Zhat`/`ph`/`jdict` in the anchors. The hat-pair `(M̂(r), ẑ(r))` is the event `HatPairIs`
   (a predicate on `ζ` and a marked class `p`), and (7.7) is `μ {ζ | HatPairIs r ζ p} = uTiltedLaw W r {p}`.
7. **Lemmas 7.5-7.8** are stated on the same hat stage `stageN ζ k` with `k + 1 = τ̂_r^R`, with `∀ε ∃A ∀r`
   (AUTO-9). Exponents are `2/dL`, `2/dS` of `gammaOf W` (the fclt front's `gammaOf`).
8. **Section 8 does not use `Weights`.** `Weights.nonDiag` ((1.5)) fails for `Ω⁰`, and `Weights.lawZ`, `.c`, `.U`
   all take `Weights`. New structure `DiagWeights` (fields (1.3), (1.4) verbatim, `diag` replacing `nonDiag`)
   with its own `c`, `nu`, `lawZ`, `sigmaL`; everything downstream of `lawZ` that does not mention `Weights`
   (`stage`, `Zwalk`, `Vtx`, `XDPKind.dist`, `Wiener`) is reused unchanged (checked, Section 1.5). Lemma 8.2 is
   a deterministic identity valid for all `ξ` with all steps in the support of `ν⁰`; the a.s. form
   is what is stated.
9. **Errata respected.** E-1: the off-by-one in (8.2) is already absorbed (`1 + drawupMax` below). E-2: `maxDrawup`
   is the maximal drawup `sup_t (f t - inf_{s ≤ t} f s)`, not the range. AUTO-9: every "with probability → 1
   uniformly" is `∀ε ∃A ∀r`.

## 1. Exact statement candidates (elaborated)

### 1.0 Fronts assumed from the Thm 1.6 design

`gammaOf W := Real.sqrt (4/π * Real.arccos (-W.rho))`, `dL γ = 2 - γ²/2`, `dS γ = 2 + γ²/2` (and
`rhoOfGamma γ = -cos(γ² π/4)`) are the draft defs of `review/plans/fclt-design.md` C1. The §7 statements
consume only `gammaOf`, `dL`, `dS`. If those names change, the substitution is textual. `W.rho` is
`BipolarBusemann.Weights.rho` (`Frozen/Diffusive/Weights_rho`).

### 1.1 Def 1.10, Lemma 7.1, Def 7.2 (`Def110.lean`)

```lean
module

public import Mathlib
public import BipolarBusemann.Frozen.Anchors.lemma_2_18
public import BipolarBusemann.Frozen.Infinite.Weights_U
public import BipolarBusemann.Frozen.Maps.instMeasurableSpaceMnlr

/-! Probe: Def 1.10, Lemma 7.1, Def 7.2 statement candidates. -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace BipolarUniversality
open BipolarBusemann

/-- `M_r = ⋃_{n,ℓ} M_{n,ℓ,r}`: maps with right boundary length `r`. -/
def MRight (r : ℕ) : Type := Σ n ℓ : ℕ, Mnlr n ℓ r

instance (r : ℕ) : MeasurableSpace (MRight r) := ⊤

/-- Unnormalised mass `(ℓ(m)+1) c^{s(m)} ∏ ω^{f(m)}` of (1.22). -/
def leftTiltedMass (W : Weights) {r : ℕ} (m : MRight r) : ℝ≥0∞ :=
  ((m.2.1 : ℝ≥0∞) + 1) * W.c ^ m.1 * (weight W.ω m.2.2 : ℝ≥0∞)

/-- `C̃_r`. -/
def leftTiltedTotal (W : Weights) (r : ℕ) : ℝ≥0∞ := ∑' m : MRight r, leftTiltedMass W m

/-- Def 1.10: the law (1.22). -/
def leftTiltedLaw (W : Weights) (r : ℕ) : Measure (MRight r) :=
  (leftTiltedTotal W r)⁻¹ • Measure.sum fun m => leftTiltedMass W m • Measure.dirac m

/-- Def 1.10 well-definedness. -/
theorem def_1_10_wellDefined (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    0 < leftTiltedTotal W r ∧ leftTiltedTotal W r < ⊤ := by
  sorry

theorem def_1_10_prob (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    IsProbabilityMeasure (leftTiltedLaw W r) := by
  sorry

/-- Lemma 7.1 (7.4): `E[L(τ)+1 | E] < ∞`. -/
theorem lemma_7_1_integrable (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    ∫⁻ ξ, (((Zwalk ξ (tauR r ξ).toNat).1 + 1).toNat : ℝ≥0∞)
      ∂(ProbabilityTheory.cond W.lawZ (eventR r)) < ⊤ := by
  sorry

/-- `U(j) - U(j-1)` with `U(-1) = 0`. -/
def uJump (W : Weights) (j : ℕ) : ℝ≥0∞ :=
  if j = 0 then W.U 0 else W.U (j : ℝ≥0) - W.U ((j - 1 : ℕ) : ℝ≥0)

/-- Pairs `(m, z)`: `z` is the vertex of the left boundary at distance `j ∈ [0,ℓ]` from the sink. -/
def MRightMarked (r : ℕ) : Type := Σ n ℓ : ℕ, Mnlr n ℓ r × Fin (ℓ + 1)

instance (r : ℕ) : MeasurableSpace (MRightMarked r) := ⊤

def uTiltedMass (W : Weights) {r : ℕ} (p : MRightMarked r) : ℝ≥0∞ :=
  uJump W (p.2.2.2 : ℕ) * W.c ^ p.1 * (weight W.ω p.2.2.1 : ℝ≥0∞)

def uTiltedTotal (W : Weights) (r : ℕ) : ℝ≥0∞ := ∑' p : MRightMarked r, uTiltedMass W p

/-- Def 7.2: the law (7.7). -/
def uTiltedLaw (W : Weights) (r : ℕ) : Measure (MRightMarked r) :=
  (uTiltedTotal W r)⁻¹ • Measure.sum fun p => uTiltedMass W p • Measure.dirac p

theorem def_7_2_wellDefined (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    0 < uTiltedTotal W r ∧ uTiltedTotal W r < ⊤ := by
  sorry

end BipolarUniversality
end
```

Notes.
- `leftTiltedMass` is the (1.22) weight `(ℓ(m)+1) c^{s(m)} ∏ ω^{f(m)}`; `m.1 = n = s(m)` is the edge count of
  `Mnlr n ℓ r` (paper.txt:L4650: "size of m, i.e. its number of edges"), `weight` is the Frozen
  `∏ ω^{f_{a,b}}`.
- (7.3) of Lemma 7.1 is **exactly the sealed `BipolarBusemann.lemma_2_18`** (law of `runSteps (walkPrefix ξ (k-1))`
  under `cond lawZ (eventR r)` with `tauR r ξ = k`, normaliser `lawZ (eventR r) ∈ (0,1)`); so no new anchor is
  needed for (7.3). Only (7.4) is new: `lemma_7_1_integrable` writes `E[L(τ)+1 | E] < ∞` as a lintegral under
  `cond W.lawZ (eventR r)`; `.toNat` is exact because `L ≥ 0` on `E`. `eventR`, `tauR` are Frozen (`KMSW/eventR`,
  `KMSW/tauR`).
- `def_1_10_wellDefined` follows from lemma_2_18 and `lemma_7_1_integrable`: on `{M'(r)=m}` we have `L(τ)=ℓ(m)`
  (BGW26a Lemma 2.7(1)), so `C̃_r = C_r · E[L(τ)+1 | E]` (finite by (7.4), positive since `C_r > 0`). The identity
  `C̃_r = C_r E[L(τ)+1|E]` is a `tsum` over classes of `(ℓ+1) · P(M'(r) = m | E)`; packet S7-A.
- `uJump W j = U(j) - U(j-1)`, `U(-1) = 0` (truncated subtraction is exact because `U` is monotone).
- `MRightMarked r` records `(m, j)` with `j in [0, ℓ]` the distance of the marked left-boundary vertex from the
  sink (Q5: automorphism-free, so pairs = marked classes).
- `def_7_2_wellDefined`: total mass is `∑_m U(ℓ(m)) c^{s(m)} ∏ ω^{f(m)}` (the sum over `j ∈ [0,ℓ]` of `uJump`
  telescopes to `U(ℓ)`), and `(ℓ+1)/μ ≤ U(ℓ) ≤ ℓ+1` (`add_one_div_mean_le_renewalU`, `renewalU_le`) compares it with
  `C̃_r`, hence it is finite (and positive) by `def_1_10_wellDefined`. This direct route avoids using Lemma 7.4
  (which is how the paper orders it: (7.7) normalisation is a by-product of Lemma 7.4, but we do not need it).

### 1.2 The cell M_{0,n} and Cors 1.12, 1.13 (`Cell.lean`)

```lean
module

public import Mathlib
public import BipolarBusemann.Frozen.Anchors.lemma_2_18
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist
public import BipolarBusemann.Frozen.Geodesic.geodLen_opt
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarBusemann.Frozen.Maps.IsSourceV
public import DirectedDistances.PlanarMap.GeneralEndpointGeodesic

/-! Probe: M_{0,n}, its boundaries, Cors 1.11-1.13. -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace BipolarUniversality
open BipolarBusemann

-- stand-ins for the Thm 1.6 front (fclt-design.md C1)
def rhoOfGamma (γ : ℝ) : ℝ := -Real.cos (γ ^ 2 * Real.pi / 4)
def dL (γ : ℝ) : ℝ := 2 - γ ^ 2 / 2
def dS (γ : ℝ) : ℝ := 2 + γ ^ 2 / 2
def gammaOf (W : Weights) : ℝ := Real.sqrt (4 / Real.pi * Real.arccos (-W.rho))

/-- Vertices of the stage map `m_{0,k}` of the KMSW procedure: the vertex ids `< nv`.  A type synonym
so that no global `Quiver` instance is placed on `ℕ`. -/
def StageVtx (s : KState) : Type := {v : ℕ // v < s.nv}

/-- The quiver of present (non-missing) directed edges of a KMSW state (`tail → head`). -/
instance instQuiverStageVtx (s : KState) : Quiver (StageVtx s) where
  Hom x y := {e : ℕ // e < s.E.length ∧ (s.edge e).missing = false ∧
    (s.edge e).tail = x.1 ∧ (s.edge e).head = y.1}

/-- `v` is a vertex of the lower boundary (`LL ∪ LR`, Def 3.2 reading). -/
def IsLowerBdyVtx (s : KState) (v : ℕ) : Prop :=
  ∃ e ∈ s.LL ++ s.LR, (s.edge e).tail = v ∨ (s.edge e).head = v

/-- `v` is a vertex of the upper boundary (`UL ∪ UR`). -/
def IsUpperBdyVtx (s : KState) (v : ℕ) : Prop :=
  ∃ e ∈ s.UL ++ s.UR, (s.edge e).tail = v ∨ (s.edge e).head = v

/-- `v` has an outgoing non-missing edge. -/
def HasOutEdge (s : KState) (v : ℕ) : Prop :=
  ∃ e < s.E.length, (s.edge e).missing = false ∧ (s.edge e).tail = v

/-- `v` has an incoming non-missing edge. -/
def HasInEdge (s : KState) (v : ℕ) : Prop :=
  ∃ e < s.E.length, (s.edge e).missing = false ∧ (s.edge e).head = v

/-- `v` is the head of an edge of the lower-right boundary (lies to the right of the root edge). -/
def IsLRHeadVtx (s : KState) (v : ℕ) : Prop :=
  ∃ e ∈ s.LR, (s.edge e).head = v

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

end BipolarUniversality
end
```

Notes.
- `XDPKind.ldp.dist x y : WithBot ℕ∞` is `-∞` when no directed path, so "sup over pairs" is `∃ x y, bound ≤ dist`
  for the lower bound and `∀ x y, dist ≤ bound` for the upper bound (the sup includes x = y, harmless, S4 1.2).
  With `⊥ ≤` everything the existential lower bound is only satisfiable by a connected pair; that matches
  the paper's "sup of LDP".
- Cor 1.12's `n ≥ 1` and `1 < C` are as in the paper. `stage ξ 0 n` is `M_{0,n}` (E1: stage index n = n steps).
- Cor 1.13 has three bullets in one event (the paper's "with probability at least 1 - δ" is for the conjunction).
  Bullet 3 uses `x = tail of edge 0` (source x_0, the root edge) and the LR heads as the right boundary
  `∂^R M_{0,n}` (vertices to the right of the root edge, `IsLRHeadVtx`). This is the reading used in S4 Q3.
- The qualifiers `HasOutEdge`/`HasInEdge` are exactly the repairs of S4 Q3 (dead vertices of the lower-left
  chain, Remark 2.12 of [BGW26a]).
- One could instead phrase bullets with `Vtx` of `stage` (the id-quiver `instQuiverVtx`); we keep `StageVtx`
  because the cell is a *finite* object and the final anchor should not mention the infinite-map `Vtx`.

### 1.3 Cor 1.11 and Cor 7.3 (`Cor111.lean`)

```lean
/-- `v` lies on the right boundary of the finite directed map `M`: it is an endpoint of a present edge on the
external face that is oriented with the external face on its right. -/
def IsRightBdyVtx {N : ℕ} (M : DirectedMapWithMissing (Fin N)) (v : MapVertex M) : Prop :=
  ∃ d : Fin N, M.IsOuter d ∧ ¬ M.missing d ∧ ¬ M.tail d ∧
    (dartTailVertex M d = v ∨ dartHeadVertex M d = v)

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

theorem cor_7_3 (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ r : ℕ, 1 ≤ r →
      1 - δ ≤ (uTiltedLaw W r).real {p : MRightMarked r |
        (∃ h : ℕ, geodLen? XDPKind.ldp p.2.2.1 = some h ∧
          C⁻¹ * (r : ℝ) ^ (2 / dL (gammaOf W)) ≤ h ∧ (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dL (gammaOf W))) ∧
        (∃ h : ℕ, geodLen? XDPKind.sdp p.2.2.1 = some h ∧
          (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dS (gammaOf W))) ∧
        (∀ M : Rep p.1 p.2.1 r, Quotient.mk (isoSetoid p.1 p.2.1 r) M = p.2.2.1 →
          ∃ s y : MapVertex M.1, IsSourceV M.1 s ∧ IsRightBdyVtx M.1 y ∧
            (((⌈C⁻¹ * (r : ℝ) ^ (2 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
              XDPKind.sdp.dist s y)} := by
  sorry

end BipolarUniversality
end
```

Notes.
- `IsRightBdyVtx` is stated on the DLQG1 finite carrier `DirectedMapWithMissing (Fin N)` of `Rep n ℓ r`
  (the carrier of `Mnlr`), via `GeneralEndpointGeodesic`'s `MapVertex`, `dartTailVertex`, `dartHeadVertex`
  (the allowed import, `DLQG1Imports`). `IsSourceV` is Frozen (`Maps/IsSourceV`). `XDPKind.sdp.dist` needs a
  `Quiver (MapVertex M.1)` instance: this is the instance already used by the bipolar-busemann `geodLen?`
  development (checked by elaboration of the probe).
- Bullet 3 of Cor 1.11 is "there are a source `s` and a right-boundary vertex `y` with SDP(s,y) ≥ C⁻¹ r^{2/dS}"
  (the paper's lower bound for the SDP distance from a source to the right boundary). The exponents are
  `r^{2/d_L}` (LDP) and `r^{2/d_S}` (SDP) (S4 1.4, T6); for triangulations `d_L = 4/3`, `d_S = 8/3`, so
  `2/d_L = 3/2`, `2/d_S = 3/4`, consistent with [BG25 Thm 1.11].
- `cor_7_3` is the same triple of bullets under `uTiltedLaw` (the marked law). `cor_1_11` follows from `cor_7_3`
  by marginalising (T6 in S4): the left-tilted law is a marginal of the marked law up to the constant `U`
  replaced by `(ℓ+1)`; this is the only deduction needed and is the content of packet S7-M.
- Bullet 3 quantifies over all representatives `M` of the class `m.2.2`; since all representatives are
  isomorphic and `IsSourceV`, `IsRightBdyVtx`, `dist` are isomorphism-invariant this is equivalent to one
  representative (packet S7-M carries the isomorphism-invariance lemma).

### 1.4 Lemma 7.4 and Lemmas 7.5-7.8 (`Lemma74.lean`)

```lean
/-- Vertices of the stage map. -/
def StageVtx (s : KState) : Type := {v : ℕ // v < s.nv}

instance instQuiverStageVtx (s : KState) : Quiver (StageVtx s) where
  Hom x y := {e : ℕ // e < s.E.length ∧ (s.edge e).missing = false ∧
    (s.edge e).tail = x.1 ∧ (s.edge e).head = y.1}

/-- `v` is an endpoint of an edge of the lower-right boundary `LR` of the state. -/
def IsLRBdyVtx (s : KState) (v : ℕ) : Prop :=
  ∃ e ∈ s.LR, (s.edge e).tail = v ∨ (s.edge e).head = v

/-- `τ̂_r^R = min {n ≥ 0 : R̂(n) = -r}` for the quadrant walk `ζ`. -/
def hatTauR (r : ℕ) (ζ : ℕ → Step) : ℕ∞ :=
  ⨅ n ∈ {n : ℕ | (ZwalkN ζ n).2 = -(r : ℤ)}, (n : ℕ∞)

/-- The `i`-th vertex (`0 ≤ i ≤ |UL|`) of the upper-left boundary of a state. -/
def ulVtx (s : KState) (i : ℕ) : Option ℕ :=
  if i = 0 then (s.UL[0]?).map fun e => (s.edge e).tail
  else (s.UL[i - 1]?).map fun e => (s.edge e).head

/-- Index (from the source) of `ẑ`: the last vertex of the upper-left boundary of the state which is on the
left boundary of the quadrant map built from `ζ`. -/
def zHatIdx (ζ : ℕ → Step) (s : KState) : ℕ :=
  sSup {i : ℕ | ∃ v, ulVtx s i = some v ∧ ∃ m, leftBdyVtx ζ m = some v}

/-- `(M̂(r), ẑ(r))` of the quadrant walk `ζ` is the pair `p`: the class of `M̂(r)` is `p.2.2.1` and the
distance from `ẑ(r)` to the sink along the left boundary is `p.2.2.2`. -/
def HatPairIs (r : ℕ) (ζ : ℕ → Step) (p : MRightMarked r) : Prop :=
  ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧ KReps (stageN ζ k) p.2.2.1 ∧
    (stageN ζ k).UL.length - zHatIdx ζ (stageN ζ k) = (p.2.2.2 : ℕ)

theorem lemma_7_4_law (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    (r : ℕ) (hr : 1 ≤ r) :
    (∀ p : MRightMarked r, μ {ζ | HatPairIs r ζ p} = uTiltedLaw W r {p}) ∧
    μ {ζ | ∀ p : MRightMarked r, ¬ HatPairIs r ζ p} = 0 := by
  sorry

theorem lemma_7_4_edges (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 < A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - ε ≤ μ.real {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        A⁻¹ * (r : ℝ) ^ 2 ≤ (((stageN ζ k).E.filter fun e => !e.missing).length : ℝ) ∧
        (((stageN ζ k).E.filter fun e => !e.missing).length : ℝ) ≤ A * (r : ℝ) ^ 2} := by
  sorry

theorem lemma_7_5 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 < A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - ε ≤ μ.real {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → y.1 = endId ζ k true →
          XDPKind.ldp.dist x y ≤
            (((⌊A * (r : ℝ) ^ (2 / dL (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)} := by
  sorry

theorem lemma_7_6 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 < A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - ε ≤ μ.real {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → y.1 = endId ζ k true →
          (((⌈A⁻¹ * (r : ℝ) ^ (2 / dL (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.ldp.dist x y} := by
  sorry

theorem lemma_7_7 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 < A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - ε ≤ μ.real {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        ∃ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false ∧ IsLRBdyVtx (stageN ζ k) y.1 ∧
          (((⌈A⁻¹ * (r : ℝ) ^ (2 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.sdp.dist x y} := by
  sorry

theorem lemma_7_8 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 < A ∧ ∀ r : ℕ, 1 ≤ r →
      1 - ε ≤ μ.real {ζ | ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧
        ∀ x y : StageVtx (stageN ζ k), x.1 = endId ζ 0 false → y.1 = endId ζ k true →
          XDPKind.sdp.dist x y ≤
            (((⌊A * (r : ℝ) ^ (2 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)} := by
  sorry

end BipolarUniversality
end
```

Notes.
- `stageN ζ k` is `M̂_{0,k}` of the quadrant walk, `stageN` and `endId` are Frozen (`Infinite/stage`, `endId`).
  `endId ζ 0 false` is `x_0` (the source), `endId ζ k true` is the terminal vertex `λ̂_k` tail/head of the last
  edge (the live vertex `x_r` when `k + 1 = τ̂_r^R`, paper's sink of `M̂^(r)`).
- `hatTauR r ζ = k + 1` encodes the stopping index (paper's `τ̂_r^R`) with the usual `⨅` over a set of naturals
  (value `⊤` when empty). All five statements assert the existence of `k` with `hatTauR r ζ = k + 1`; the a.s.
  finiteness is part of `lemma_7_4_law` (second conjunct).
- `lemma_7_4_law` splits (7.7) into per-atom equality plus a.s. totality; the statement is about the pair
  `(class of M̂(r), distance of ẑ(r) from the sink)`. `HatPairIs` bundles three facts: (i) the stopping index,
  (ii) the class is a `KReps`-representative of the stage (Frozen `KMSW/KReps`), (iii) the sink distance
  `|UL| - zHatIdx`. `zHatIdx` is `sSup` of indices `i` of UL vertices lying on the left boundary of the quadrant
  map (`leftBdyVtx`, Frozen), which is the paper's "last vertex of ∂^L M^(r) on ∂^L M̂_{0,∞}".
- `lemma_7_4_edges` is the edge count (7.12 of S4 numbering): `A⁻¹ r² ≤ #edges ≤ A r²`, counted as non-missing
  records of `(stageN ζ k).E`. S4 notes it is not consumed by the Cor 7.3 route, but it is a numbered statement.
- Lemmas 7.5 (LDP upper), 7.6 (LDP lower), 7.7 (SDP lower), 7.8 (SDP upper) are stated for the *hat cell*
  `stageN ζ k` between its source `endId ζ 0 false` and sink `endId ζ k true`, with the same events as the paper's
  `M^(r)`. SDP statements use `∀ x y` (lemma 7.8) or `∃ x y` with `IsLRBdyVtx` (lemma 7.7).
- Lemma 7.8's upper bound is on `SDP(x_0, x_r)`-type distances between source and sink, not on a sup. This is the
  paper's statement (S4 1.6).

### 1.5 Section 8 (`Sec8.lean`)

```lean
module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.Step_vec
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Zwalk
public import BipolarBusemann.Frozen.Infinite.stage
public import BipolarBusemann.Frozen.Infinite.Vtx
public import BipolarBusemann.Frozen.Infinite.instQuiverVtx
public import BipolarBusemann.Frozen.Geodesic.XDPKind_dist
public import BipolarBusemann.Infrastructure.Brownian.Wiener

/-! Probe: Section 8, the case `γ = 0` (`Ω⁰`). -/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace BipolarUniversality
open BipolarBusemann

/-- `Ω⁰ = (ω⁰_{a,b})` of Section 1.5: weights with `ω⁰_{a,b} ≠ 0 → a = b`, satisfying (1.3), (1.4);
(1.5) is not assumed (it fails). Fields (1.3)/(1.4) are copied verbatim from `Weights`. -/
structure DiagWeights where
  ω : ℕ+ → ℕ+ → ℝ≥0
  η : ℝ
  η_pos : 0 < η
  diag : ∀ a b : ℕ+, a ≠ b → ω a b = 0
  sum_left : ∑' p : ℕ+ × ℕ+, (((p.1 : ℕ) - 1 : ℕ) : ℝ≥0∞) * (ω p.1 p.2 : ℝ≥0∞) = 1
  sum_right : ∑' p : ℕ+ × ℕ+, (((p.2 : ℕ) - 1 : ℕ) : ℝ≥0∞) * (ω p.1 p.2 : ℝ≥0∞) = 1
  moment : ∑' p : ℕ+ × ℕ+,
      (((p.1 : ℕ) : ℝ≥0∞) ^ (2 + η) + ((p.2 : ℕ) : ℝ≥0∞) ^ (2 + η)) * (ω p.1 p.2 : ℝ≥0∞) < ⊤

/-- `c = (1 + ∑ ω⁰_{a,b})⁻¹`. -/
def DiagWeights.c (D : DiagWeights) : ℝ≥0∞ := (1 + ∑' p : ℕ+ × ℕ+, (D.ω p.1 p.2 : ℝ≥0∞))⁻¹

/-- The masses of `ν⁰` of (1.25) (= (1.6) for `Ω⁰`). -/
def DiagWeights.nuMass (D : DiagWeights) : Step → ℝ≥0∞
  | .east => D.c
  | .face x y => D.c * (D.ω y.succPNat x.succPNat : ℝ≥0∞)

/-- The step distribution `ν⁰` on `I`. -/
def DiagWeights.nu (D : DiagWeights) : Measure Step :=
  Measure.sum fun s => D.nuMass s • Measure.dirac s

/-- The law of the two-sided walk increments `Z⁰`. -/
def DiagWeights.lawZ (D : DiagWeights) : Measure (ℤ → Step) :=
  Measure.infinitePi fun _ => D.nu

instance (D : DiagWeights) : IsProbabilityMeasure D.nu := by
  sorry

instance instIsProbabilityMeasureDiagLawZ (D : DiagWeights) : IsProbabilityMeasure D.lawZ := by
  unfold DiagWeights.lawZ; infer_instance

/-- `σ_{L⁰}` computed from `ν⁰` as in (1.7). -/
def DiagWeights.sigmaL (D : DiagWeights) : ℝ :=
  Real.sqrt (ProbabilityTheory.variance (fun s : Step => ((s.vec.1 : ℤ) : ℝ)) D.nu)


def StageVtx (s : KState) : Type := {v : ℕ // v < s.nv}
instance instQuiverStageVtx (s : KState) : Quiver (StageVtx s) where
  Hom x y := {e : ℕ // e < s.E.length ∧ (s.edge e).missing = false ∧
    (s.edge e).tail = x.1 ∧ (s.edge e).head = y.1}

/-- `diam_L`: the supremum of `LDP(x,y)` over all pairs of vertices of the state map. -/
def diamL (s : KState) : WithBot ℕ∞ :=
  ⨆ x : StageVtx s, ⨆ y : StageVtx s, XDPKind.ldp.dist x y

/-- `diam_S`: the supremum of `SDP(x,y)` over the pairs with `SDP(x,y) < ∞`. -/
def diamS (s : KState) : ℕ∞ :=
  ⨆ x : StageVtx s, ⨆ y : StageVtx s, ⨆ _ : XDPKind.sdp.dist x y ≠ ⊤, (XDPKind.sdp.dist x y).unbotD 0

/-- `D_n = max_{t ∈ [0,n]} (L⁰(t) - min_{u ∈ [0,t]} L⁰(u))` of Lemma 8.2. -/
def drawupMax (ξ : ℤ → Step) (n : ℕ) : ℤ :=
  (Finset.range (n + 1)).sup' ⟨0, by simp⟩ fun t =>
    (Zwalk ξ t).1 - (Finset.range (t + 1)).inf' ⟨0, by simp⟩ fun u => (Zwalk ξ u).1

/-- Lemma 8.1. -/
theorem lemma_8_1 (D : DiagWeights) :
    ∀ᵐ ξ ∂D.lawZ, ∀ (x y : Vtx ξ) (p q : Quiver.Path x y), p.length = q.length := by
  sorry

/-- Lemma 8.2. -/
theorem lemma_8_2 (D : DiagWeights) :
    ∀ᵐ ξ ∂D.lawZ, ∀ n : ℕ,
      diamL (stage ξ 0 n) = (((1 + drawupMax ξ n).toNat : ℕ∞) : WithBot ℕ∞) ∧
      diamS (stage ξ 0 n) = ((1 + drawupMax ξ n).toNat : ℕ∞) := by
  sorry

open BipolarBusemann.Infrastructure.Brownian in
/-- `f ↦ sup_{t ∈ [0,1]} (f(t) - inf_{s ∈ [0,t]} f(s))` (E-2: the maximal drawup, not the range). -/
def maxDrawup (f : ContPath) : ℝ :=
  ⨆ t : Set.Icc (0 : ℝ≥0) 1, (f.1 t - ⨅ s : Set.Icc (0 : ℝ≥0) t, f.1 s)

open BipolarBusemann.Infrastructure.Brownian in
/-- Prop 1.14 (1.26): convergence in distribution to `σ_{L⁰} sup_t (B_t - inf_{s ≤ t} B_s)`, `B` the
canonical Brownian motion (coordinate process of Wiener measure). -/
theorem prop_1_14 (D : DiagWeights) :
    (TendstoInDistribution
      (fun (n : ℕ) (ξ : ℤ → Step) =>
        (((diamL (stage ξ 0 n)).unbotD 0 : ℕ∞).toNat : ℝ) / Real.sqrt n)
      atTop (fun f : ContPath => D.sigmaL * maxDrawup f) (fun _ => D.lawZ) wienerMeasure) ∧
    (TendstoInDistribution
      (fun (n : ℕ) (ξ : ℤ → Step) => ((diamS (stage ξ 0 n)).toNat : ℝ) / Real.sqrt n)
      atTop (fun f : ContPath => D.sigmaL * maxDrawup f) (fun _ => D.lawZ) wienerMeasure) := by
  sorry

end BipolarUniversality
end
```

Notes.
- `DiagWeights` has exactly (1.3) (`moment`) and (1.4) (`sum_left`, `sum_right`) of the paper, and `diag`; Busemann's
  `Weights` has additional `nonDiag` ((1.5)), `c`, `ρ`-related fields. `DiagWeights.ω` is read `ω y.succPNat x.succPNat`
  for the face step `(-x, y)` exactly as `Weights.nuMass` does in the Frozen `lawZ` (indices must be re-checked against `Frozen/Walk/Weights*.lean` by
  packet S8-A: a mismatch only swaps `ω⁰_{a,b}` with `ω⁰_{b,a}`, harmless because `ω⁰` is diagonal).
  Non-vacuity (hard rule 3): the witness `ω⁰_{2,2} = 1`, all others `0`, satisfies `sum_left`/`sum_right`
  (`(2-1)·1 = 1`) and `moment`; its `ν⁰` is `c = 1/2` on `east = (1,-1)` and on `face 1 1 = (-1,1)`,
  i.e. the simple random walk, `σ_{L⁰} = 1`. Packet S8-A proves `DiagWeights.exists` with this witness and
  `0 < σ_{L⁰}` in general (needed to make the limit non-degenerate; it follows from `ν⁰(east) = c > 0`,
  and `ν⁰(face a a) > 0` for some `a`).
- `instIsProbabilityMeasureDiagLawZ` is needed for `TendstoInDistribution` (instance argument); the underlying
  `IsProbabilityMeasure D.nu` is a packet-S8-A lemma (mass `c(1 + ∑ ω) = 1`).
- `diamL` is a sup over *all* ordered pairs in `WithBot ℕ∞` (LDP is `-∞` without a path; the sup is `⊥` only for empty
  maps, not an issue because `stage ξ 0 n` has at least two vertices). `diamS` is the sup of *finite* SDP distances,
  returned in `ℕ∞`; for `Ω⁰` all directed path lengths between two vertices coincide (Lemma 8.1) so LDP = SDP whenever
  both are finite, and the two diameters differ only through connectedness (Lemma 8.2 asserts they are equal).
- `lemma_8_1` is `Vtx ξ` of the *infinite* map, `M⁰_{-∞,∞}`, with the id-quiver `instQuiverVtx`; the finite-cell
  version is `lemma_8_2`'s first part.
- Prop 1.14 uses Mathlib's `TendstoInDistribution` against the Wiener measure of
  `BipolarBusemann.Infrastructure.Brownian.Wiener` (`ContPath`, `wienerMeasure`). `D.sigmaL` is `σ_{L⁰}` (computed from
  `ν⁰` as in (1.7)); the limit is `σ_{L⁰} · sup_{t ∈ [0,1]} (B_t - inf_{s ≤ t} B_s)` (E-2).

### 1.6 What needs `W : Weights` and what does not

Checked by reading the Frozen sources (`Walk/Weights*.lean`, `KMSW/*`, `Infinite/*`, `Geodesic/*`).

| Object | Needs `Weights`? | Consequence |
|---|---|---|
| `Step`, `Step.vec`, `Step.swap`, `Zwalk`, `ZwalkN`, `walkPrefix`, `runSteps`, `KState`, `stage`, `stageN` | no | reused verbatim for `Ω⁰` |
| `Vtx ξ`, `instQuiverVtx`, `XDPKind.dist`, `geodLen?` | no | reused verbatim |
| `tauR`, `eventR`, `endId`, `leftBdyVtx`, `xk` | no (only `ξ`/`ζ`) | reused |
| `Weights.c`, `.nuMass`, `.nu`, `.lawZ`, `.lawN`, `.U`, `.rho`, `.dual` | yes | `DiagWeights` gets its own `c`, `nu`, `lawZ`, `sigmaL` (Section 1.5); `.dual`, `.U`, `.rho` are not needed in section 8 |
| `IsQuadrantLaw W a μ` | yes (via `W.lawZ`/`W.U`) | not needed for §8 (no quadrant argument is used in Lemma 8.1, 8.2) |
| `Zhat`, `ph`, `jdict`, `lemma413_BR2_ae` | yes | used only in §7 (general `W`) |
| `lemma_2_18` | yes | `W.lawZ`; §7 only |
| `Weights.lawZ` as `Measure.infinitePi` of `W.nu` | yes | the `DiagWeights.lawZ` of Section 1.5 is the same construction on `D.nu` |

Conclusion: no generic "step-law parameter" refactor of the Frozen layer is needed. The only duplicated pieces are
`c`, `nuMass`, `nu`, `lawZ` (about 30 lines, all in `Sec8`) and the instance `IsProbabilityMeasure D.nu`.
Alternative (rejected): replace `Weights` by a structure with `nonDiag` as a `Prop` argument. That changes sealed
anchors (violates Hard rule 1), and the fclt design needs `nonDiag` for `rho > -1` (`γ>0`).
Cosmetic: the Frozen `Weights` docstring numbers (1.3)/(1.4)/(1.5) as nonDiag/sums/moment, whereas the paper's
numbering is moment (1.3), sums (1.4), nonDiag (1.5); our `DiagWeights` docstring follows the paper.

## 2. Routes

Legend: **T** DLQG1 template (module under `.lake/packages/DirectedDistances/DirectedDistances/`; read-only
pattern, never imported); **Δ** what changes; **B** Busemann theorem/infrastructure that supplies the input;
**Θ** input from Thm 1.6/1.9/Prop 1.7 (exact form in Section 3). Sizes: S <= 100, M 100-400, L 400-1500 lines.
G-numbers are S4's. Gaps with no number are new here (named N1...).

### 2.0 Common infrastructure (used by several routes)

- **I1 Tail estimates for ladder epochs (G8).** `P(τ_{-m} > n) ≤ C m n^{-1/2}`; `τ_{±r}/r²` tight, uniform in `r`,
  `n`, `A`; lower tail `P(τ_r ≤ ε r²) → 0` by Kolmogorov. B: `Infrastructure/Walk/Fluct/{Persistence,Renewal}.lean`
  (persistence bounds `P(min_{j≤n} S_j > -m)`, `renewalU_le`, `add_one_div_mean_le_renewalU`). Generic file
  `Infrastructure/Walk/LadderTails.lean`, M-L. No Thm 1.6/1.9 input (finite variance of `L`, `R` only, Weights moment).
- **I2 Truncation/second-moment replacement of Hoeffding (G4).** `P(max_{j≤n}|Z(j)| > A^ε n^{1/2}) ≤ 4(σ_L²+σ_R²)A^{-2ε}`
  (Kolmogorov/Doob, Mathlib `maximal_ineq`), together with `σ ≤ 2 max|Z| + 1` (BGW26a 2.7(1)). Used in Cor 1.12/1.13 (Step 1)
  and in Lemmas 7.5-7.8. S-M; lives in `Infrastructure/Walk/Maximal.lean` (generic, no Frozen import).
- **I3 Live-vertex counting (P5).** `σ^L_0 = #{k ≥ 0 : τ_{-k} ≤ n}`, `σ_0^R = |LR|`, `σ_n^R = 1 + |UR|`;
  index identities (7.14)/(7.27) as statements about `xk ξ k` (already live-indexed) from `tauK`/BGW26a Lemma 4.3.
  Section7 file `Internal/Section7/LiveIndex.lean`, M (G6, uses P5).
- **I4 Boundary/embedding geometry (G1, G5, G9).** `stage ξ 0 n` embeds into `stage ξ 0 n'` and into the infinite
  map; boundary vertices of `M_{0,n}` are on the boundary of `M_{0,∞}` with identifications (7.14); shifted
  maps `M_{n,∞}` via `shiftSeq ξ n`, stationarity `X_n =d X` from shift invariance of `lawZ`. B: `QEmb`, `RestrQ`,
  `OutClosed`, `HalfToPlaneAt`, `lemma_2_13_*`, `lemma413_BR2_ae` (Section 4 internals); no frozen anchor is changed.
  This is the dominant cost (S4: DLQG1 `CellLDPUpper*` 3,555 lines, `CellSDPUpper*` ~6,000). Estimate for the
  general-weights port with the Busemann carriers: 3,000-4,500 lines in total (packets S7-D, S7-E, S7-G1, S7-G2).
- **I5 Reversal lemma (G10).** Finite-map reversal correspondence for `KState`: `stage ξ 0 n` with all edges
  reversed is the stage map of `Z̃(·) = (R(n-·)-R(n), L(n-·)-L(n))` with the dual step law; root correspondence
  `λ̃_0 ↔ λ_n^{rev}`. T: `KMSW/StageReversalPhi.lean` (416 lines: `kmswStage_exists_reversal_phi`,
  `kmswReversalPhi_present/upper/inverse/lower_preimage`, `kmswSlotLink_mirror`) and `Section7/CellSDPRevCorr`
  (`cellSdpRevCorr`). Δ: faces of arbitrary type `(a,b)` (DLQG1 only `(2,2)` triangulation faces; `Step.swap`
  replaces the symmetric `ν(-x,y)=ν(-y,x)`). B: `Step.swap`, `Weights.dual`, `nuDual` (Frozen, "dual weights"),
  `Lemma 2.14` (orientation-reversing homeomorphism of the infinite map; not enough: finite maps). M-L, 600-1,000
  lines (S7-R). Candidate for Fable if the Sonnet attempt fails on the `KState` list bookkeeping.

### 2.1 Cor 1.12 (LDP cell). Template: `Paper/Section7/{LongPath, CellLDPLower, LdpFluctuation, CellLDPUpper}*`; top: `Section1/CellLDP`

Steps (S4 2.1), renamed to the packets of Section 4.
1. **Lower bound.** (a) Deterministic long-path lemma (Lemma 7.1 of BG25; G1): in `M_{0,τ_{-k}}` there is a
   directed path of length ≥ `max(X(-l) - X(-k), 0)`. T: `LongPath*` (1,615 lines). Δ: Busemann function `X` of
   `Zhat`/`BusemannAlong` instead of the triangulation's explicit `U`; geodesic coalescence from the leftmost-geodesic
   machinery of BGW26a Lemma 4.4 (Frozen `Quadrant/qGeod*`, `coalescence?`) instead of BG25 Lemma 5.4. B: `QEmb`, `HalfToPlaneAt`, `lemma_2_13_*`, `coalescence?`. L (S7-D).
   (b) i.i.d. increments `X(-k+1) - X(-k)` and their tail `P(X(0)-X(-1) ≥ A⁻¹ n^{1/dL}) ≥ c_1 A^{dL/2} n^{-1/2}`
   (G2): Θ = Prop 1.7 (i),(ii) + Thm 1.9 (va) lower tail (Section 3, items T1, T2). S-M.
   (c) The conclusion with `m = ⌊A^{-dL/2+ε} n^{1/2}⌋` negative ladder steps (G8: `P(τ_{-(m+1)} ≤ n) ≥ 1 - cA^{-dL/2+ε}`): I1.
2. **Upper bound.** (a) `P(max_{|l|≤k}|X(l)| ≤ A k^{2/dL}) ≥ 1 - O(A^{-dL/2})` (G3): the BG25 stable-domination argument
   is replaced by Thm 1.6 plus tightness (fclt anchor) through the continuous functional `sup|f|` on the cadlag path
   space and finitely many small `k` by monotonicity; Θ = Thm 1.6 LDP (T3). M-L (S7-C1, shared with Lemma 7.7).
   (b) Step 1 boundary lengths: I2 + I3 (G4, P5). (c) Step 2: common Busemann identities (7.15)-(7.17) on `M_{0,∞}`
   and `M_{n,∞}` with one common `w` (G5; sign slip P8: state an equality or absolute values); `X_n =d X` shift
   invariance. T: `CellLDPUpperBusemannBound`, `ShiftedBusemann`. B: `qGeod*`/`coalescence?`, `prop_4_1`, `thm_1_6/1_7` for the
   shifted walk (the dependency states stationarity at the level of the maps only: the shifted Busemann function
   needs its own `BusemannAlong` for `shiftSeq ξ n`, available because `BusemannAlong` is a statement about an arbitrary
   sequence). L (S7-E). (d) Step 3 (G6): I3.
3. **Assembly.** `cor_1_12` from the lower and upper events with `δ/2` each and the finitely-many-small-`n` trick
   (the statement is for all `n ≥ 1`; small `n` handled by enlarging `C`: `LDP ≥ 1` for the pair `x_0, x_1`, and `LDP ≤ n`
   always). S.

### 2.2 Cor 1.13 (SDP cell). Template: `Paper/Section7/{SdpTri, CellSDPLower*, SdpFluctuation, CellSDPUpper*}`; top: `Section1/CellSDP`

1. **Lower bound** (bullet 3; BG25 Lemmas 7.5, 7.6). The d_S/2-stable limit has only upward jumps with unbounded
   variation (`dS/2 ∈ (1,2)`), so `P(∃ r ≤ k : X(r) ≤ -A^{-1/2} k^{2/dS}) ≥ 1 - δ/2` (G7). Discrete substitute: since
   increments are i.i.d. mean-zero with the Thm 1.9 (vb) heavy upper tail and light lower tail,
   `P(min_{r≤k} X(r) ≥ -a k^{2/dS}) → 0` as `a → 0` uniformly in `k ≥ k_0`. This is a statement about the limit of
   Thm 1.6 SDP (regularity of 0 for `(-∞,0)` for a spectrally positive process of unbounded variation); with
   Mathlib alone we use the discrete route: an elementary second-moment lower tail via the truncated increments
   (`Infrastructure/Walk/Persistence` has the upper version). L (S7-C2, Fable candidate if the discrete route fails).
   Then `P(τ_{⌈A^{-1/2}n^{1/2}⌉} ≤ n) ≥ 1 - δ/2` (G8, I1, lower tail by Kolmogorov).
2. **Upper bound** (bullets 1, 2; BG25 Lemmas 7.7, 7.8). 7.7 = Thm 1.6 + FCLT (G3 again: S7-C1). 7.8 = as Cor 1.12 steps
   1-2 (I2, I3, I4, sign slip P8) with the changed Step 3: leftmost SDP geodesic from a lower-boundary vertex `x` with an
   outgoing edge (qualifier of bullet 1; Remark 2.12), exit vertex `z`, the suffix of the geodesic stays in `M_{n,∞}`
   (left boundary of `M_{n,∞}` has no incoming edges, Lemma 2.13 + Remark 2.12), `w` on the suffix with both Busemann
   identities (7.28) (needs coalescence in both maps, `qGeod*`/`coalescence?`). G9, L-XL (S7-G1 and S7-G2, the biggest packets; T:
   `CellSDPUpper*` ~6,000 lines of which most is the exit-map/seam/oscillation geometry).
3. **Bullet 2 from bullet 1** by reversal (G10): `M̃_{0,n}` has the dual step law `ν̃(-x,y) = ν(-y,x)` (`Weights.dual`
   satisfies the `Weights` fields; same ρ, σ's swapped, same γ, dL, dS), so `cor_1_13` bullet 1 for `W.dual`
   transfers via I5 to bullet 2 for `W`. **Requires bullet 1 for all `W : Weights`** (the statement is already `∀ W`), and the
   passage `outgoing non-missing ↔ incoming non-missing`, lower ↔ upper boundary under reversal (Q3). M (S7-H).
   Δ: this is the replacement the paper makes (BG25 used the symmetry of the triangulation law).

Reversal vs reflection (S4 P10): Lemma 7.8's coupling uses reversal **plus** reflection (weights preserved: face
type `(a,b)` → `(b,a)` by rotation, back by reflection) and acts on the marked pair `(m,z)`; Cor 1.13 uses reversal only
(dual weights). These are two different correspondences in `StageReversalPhi`; I5 must expose both: `revDual`
(map-level, step law dual) and `revRefl` (class-level on `Mnlr`, weight and `U(ℓ)` invariant).

### 2.3 Lemma 7.1, Def 1.10, Def 7.2 (section 7.1-7.3 intro). Template: `Section1/BoltzmannLawDefinition`, `RightVertexMarkedBoltzmannSpace`

B: sealed `lemma_2_18` for (7.3). Δ: replace the uniform `(ℓ+1)` mark by the `uJump` mark; `∑_{j≤ℓ} uJump j = U(ℓ)` is a
`Finset.sum_range_succ` telescope.

`lemma_7_1_integrable` (7.4), proof at paper.txt:L4676-4707 (read and checked): with `σ = min{n ≥ 0 : L(n) < 0}`
(the first strict descending ladder epoch `T_1` of (7.1), `L(σ) = -H_1`) and `E = {σ > τ}`: (i) `L(n ∧ τ ∧ σ)` is a
martingale, optional stopping at the bounded time `n ∧ τ ∧ σ` gives `E L(n∧τ∧σ) = 0`; (ii) `E|L(σ)| = E H_1 = μ < ∞`
([Chu01 8.4.7]; in the dependency `μ = E H_1` is the finite mean already used in `add_one_div_mean_le_renewalU`, so this
is supplied, not reproved); (iii) `L(n∧τ∧σ) - L(σ) ≥ 0`, Fatou gives `E[L(τ∧σ) - L(σ)] ≤ -E L(σ)`; (iv)
`L(τ)1_E ≤ L(τ∧σ) - L(σ)`, hence `E[L(τ)1_E] < ∞`, divide by `P(E) = C_r > 0` (sealed `lemma_2_18`). No h-transform
is involved in (7.4). Mathlib: `MeasureTheory.Martingale`, `stoppedProcess`, optional stopping for bounded times,
`lintegral_liminf_le` (Fatou). Needs a.s. finiteness of `σ` and `τ` (finite variance, mean zero; `lemma_2_18` for `τ_r`,
`Fluct/Ladder*` for `σ`). S-M, 250-400 lines.

`def_7_2_wellDefined`: `U(ℓ)/(ℓ+1) ∈ [1/μ, 1]` (renewal sandwich, P1) gives `C_r^U ∈ [C̃_r/μ, C̃_r]`. Template: DLQG1
`Section1/BoltzmannLawDefinition`, `RightVertexMarkedBoltzmannSpace` (`MRightMarked` has the same shape; automorphisms are
trivial, Q5). Total packet S7-A: M, about 500 lines.

### 2.4 Lemma 7.4 (hat-pair law (7.7), edge count). Template: `PaperProofs/Section7/UIQBOTBoltzmann*` (126 lines, plus `Section7/HitCoupling` 413)

The quadrant walk `ζ` (law `μ` with `IsQuadrantLaw W 0 μ`: the h-transform `P̂` of the walk conditioned to stay in the quadrant),
stopped at `τ̂_r^R`. Steps (S4 2.3):
(a) Stopped h-transform identity `dP̂/dP |_{F_{τ_r}} = U(L(τ_r)) 1_E`. B: `Internal/Section4/ZhatLawStop`, `ZhatLawProb`,
`isQuadrantLaw_Phat`; needs `P̂(τ̂ < ∞) = 1`. (b) The persistent left-boundary vertices of `M̂^(r)` are the heights
`0..ℓ̂`, `ℓ̂ = min_{j ≥ τ̂} L̂(j)` (P4: time characterisations of the four boundary edges, BG25 Lemma 3.6 (i), (ii);
the sealed `lemma_3_6` is a different lemma (leftmost geodesics in the quadrant map), and BGW26a Lemma 2.7(1)/2.8 only give
(3.1)). So (i), (ii) are re-proved for the skip-up `KState` in a small file (S-M). (c) Conditional law of `ℓ̂` given the past:
`P(ℓ̂ ≤ s | past) = 1 - U(L(τ̂)-s-1)/U(L(τ̂))`, B: `Phat_forever_ge_frozen` (BGW26a Lemma 3.10 frozen form,
`Internal/Walk/Lemmas`) with `s' = x - s - 1`; hence the sink-distance law `(U(j)-U(j-1))/U(ℓ)`. (d) Strong Markov of the
h-transformed walk at `τ̂`. (e) Edge count `A⁻¹r² ≤ #E(M̂^(r)) ≤ A r²` from `A⁻¹r² ≤ τ̂_r^R ≤ A r²` via sealed `lemma_3_11`
(the conditioned FCLT `(A, ρA + √(1-ρ²)B)`, `A` Bessel-3; `R̂` drifts to `-∞` since `ρ < 0`; scaling for `r` large, small `r`
separately) plus I2 for vertex counts. Size L (1,000-1,300); Fable candidate only for (a)+(d).
Packet S7-B. Non-vacuity of the hypothesis (rule 3): `IsQuadrantLaw W 0 μ` is satisfied by `Phat` (`isQuadrantLaw_Phat`,
`exists_unique_quadrantLaw` anchor).

### 2.5 Lemma 7.5 (LDP upper, hat cell). Template: `PaperProofs/Section7/UIQBOTBoltzmann*`, `boltzmann_ldp_upper`

BG25 7.10 uses `τ_r ≤ A^{2/3}r²`, `M^(r) ⊂ M_{0,⌊A^{2/3}r²⌋}` and Cor 1.12 for the cell. Here: `τ_r ≤ A^{dL/2}r²` (I1),
`M̂^(r) ⊂ M̂_{0,n}` with `n = ⌊A^{dL/2}r²⌋` (from `τ_r = Ŝ_{τ̂}`; P4(ii), G12), then `cor_1_12` upper bound with `A^{1/2}`:
`A^{1/2}(A^{dL/2}r²)^{1/dL} = A r^{2/dL}` exactly. Inputs: `cor_1_12`, I1, sub-map monotonicity of `stageN`
(B: `planeLim`, `stage` embeddings). M (S7-L5).

### 2.6 Lemma 7.6 (LDP lower, hat cell). Template: `PaperProofs/Section7/BoltzmannLDPLower*` (2,722 lines with BG25 7.10)

Δ (S4 2.3, G13): RN derivative `U(ℓ)⁻¹ U(L'(⌊r²/C⌋)) 1{L' ≥ 0}`; Step 2/3 conditional law (7.44) and Cauchy-Schwarz
(7.45)-(7.49) with `E[(ℓ + L(N) + 1)²] ≤ (ℓ+1)² + σ_L² r²/C` and the sandwich `(ℓ+1)/μ ≤ U(ℓ) ≤ ℓ+1` (P1); `cor_1_12` lower
bound for the sub-walk; `L̂(τ̂_{⌊r/2⌋}) ≥ c_δ r` (sealed `lemma_3_11`); Kolmogorov for `τ_{⌈r/2⌉} > N`. Each modified step is a
20-80 line computation. M-L, 900-1,300 lines (S7-L6). (T4: the RN control is Step 3 of v2.)

### 2.7 Lemma 7.7 (SDP lower, hat cell). Template: `PaperProofs/Section7/BoltzmannSDPLower*`

Inclusion `M_{0,⌊A^{-1/2}r²⌋} ∩ M̂_{0,∞} ⊂ M̂^(r)` (from `τ_r = Ŝ_{τ̂}`), `τ_r > A^{-1/2}r²` whp (I1 lower tail) and `cor_1_13`
bullet 3 with `A^{1/2}`; reuse the Lemma 7.6 argument. M, 400-600 lines (S7-L5).

### 2.8 Lemma 7.8 (SDP upper, hat cell): the hard one (G15). Template: `PaperProofs/Section7/BoltzmannSDPUpper*` (`...CutCrossing/StrictCrossing/OuterCorner/Intersection`, ~1,500 lines) and `CellSDPUpper*`

Step 1 uses `cor_1_13` bullet 1 with `n = ⌊A^{dS/2}r²⌋`, `M̂^(r) ⊂ M_{0,n}` and "a directed path `P` from `x_0` to the upper
boundary of `M_{0,n}` lies in `M̂_{0,∞}`" (reachability from `x_0`, BGW26a Lemma 4.2 containment, `hatVtx_*` in
`Internal/Section4`) and "by planarity `P` must intersect `J_r`" (the boundary path from `ẑ` to `x_r`): the planar
separation lemma (G15), **Fable candidate**. Step 2: the coupling with reversal + reflection (P9, P10, T3): the event `E_1(m,z)` is
a function of the marked pair only and has probability ≥ `1-ε` for every pair with law (7.7) (Lemma 7.4); reversal +
reflection preserves (7.7) (I5, `revRefl`). L, 1,000-1,500 (S7-L8) plus the planar separation lemma (S7-P) plus I5 (S7-R).

### 2.9 Cor 7.3 and Cor 1.11 (assembly). Template: `Section1/{BoltzmannLDP, BoltzmannLawDefinition}`

`cor_7_3` from Lemma 7.4 (law) and 7.5-7.8 (events): `(uTiltedLaw W r).real{event} = μ.real{event ∘ hatPair}` by summing the
countable atoms `HatPairIs r ζ p` (law identity and a.s. totality), with the isomorphism-invariance lemma for bullet 3. `cor_1_11`
from `cor_7_3` (T6): marginalise the mark; `U(ℓ)/(ℓ+1) ∈ [1/μ, 1]` gives `C_r/C̃_r ≤ M` and `dP̃/dP ≤ M²` (paper.txt:L4814), so
`P̃(bad) ≤ M² P(bad)` and `δ` is rescaled. M, 300-500 lines (S7-M).

### 2.10 Section 8 (Prop 1.14). No DLQG1 template (new in [BGW26b]); BG25 has no analogue

- **Lemma 8.1 (G16).** S4's finding: the completed map `M̄_{0,n}` is graded, `ht(head e) = ht(tail e) + 1`. Induction over
  `stage ξ 0 n` tracking `ht` through the lists `UL/UR/LL/LR`; the invariant must be an `Inv`-style structure (reusable:
  `Internal/KMSW/Inv.lean`, `stepEast`, `stepFace`; `Inv.ssV/urV` give the boundary vertex lists). East step: the new
  edge is the first missing edge of `UR` (both endpoints already have heights, `ht(head) = ht(tail) + 1` because `UR` is a
  directed path one step beyond the terminal of `UL`) or a fresh edge to a fresh vertex. Face step `(-h,h)` (type
  `(h+1,h+1)`, here `a = b`): both boundary paths of the face have `h+1` edges from `sf` to `told`, so the heights on the new
  left path are `ht(sf) + i`. Passage to `M⁰_{-∞,∞}` by Remark 3.4 (monotone union: `stage`/`planeLim`). 300-600 lines (S8-B).
  `diag` is used only through "every face step has `x = y`". The infinite statement needs "two paths use finitely many
  edges, non-missing for `(b,-a)` large" (G17).
- **Lemma 8.2.** With heights, LDP = SDP = `ht(y) - ht(x)` along any path; `diam` is `max ht - min ht`, and `ht` along the
  boundary is `L⁰` shifted, so `diam = 1 + max_{t≤n}(L⁰(t) - min_{u≤t} L⁰(u))` (the `1` is E-1). Needs the identification of
  boundary heights with `L⁰(t)` at the time the boundary edge is added (BGW26a Lemma 2.7(1), (3.1), and the time
  characterisations P4(i),(ii) of the same file as Lemma 7.4(b); the packet S8-C reuses `Internal/Section7/LiveIndex`). 400-700 lines.
- **Prop 1.14.** `diamL(stage ξ 0 n)/√n ⇒ σ_{L⁰} sup_t (B_t - inf_{s≤t} B_s)` from Lemma 8.2 and a Donsker theorem for the
  one-dimensional walk `L⁰` plus continuity of `maxDrawup` (E-2) on `ContPath`; the `1 +` and the discretisation error
  `≤ max|ΔL⁰|/√n → 0`. B: `Infrastructure/Walk/Donsker/{Poly,ConvWalk,ConvStep,TightWalk}` (`polyWalk`, planar) and
  `Infrastructure/Brownian/{Wiener,WienerPlanar}`. For `Ω⁰`, `ρ = -1` so `Cov(L⁰,R⁰)` is degenerate; verify the Donsker
  there does not need a non-degenerate covariance (it is stated for step laws with finite variance, check `DonskerC.lean`);
  otherwise a 1-d Donsker corollary is added in `Infrastructure/`. Mathlib `TendstoInDistribution.continuous_comp` and a
  Slutsky-type lemma for adding an `o_P(1)` term. 400-600 lines (S8-D).

## 3. Inputs from Thm 1.6, Thm 1.9, Prop 1.7 (exact form)

All three are anchors of other fronts: Prop 1.7 = sealed `thm_1_7_i/ii/iii/iv`, Thm 1.9 = the tail anchors of the
Thm 1.9 front (not yet frozen), Thm 1.6 = `thm_1_6_ldp/sdp` (fclt design, Section "Statement shape"). The §7 packets
consume only the following forms; `X` is the Busemann function in the `BusemannAlong XDPKind.xdp Set.univ ... (xk (shiftSeq ξ 0))`
sense, `α_L = dL(γ)/2 ∈ (0,1)`, `α_S = dS(γ)/2 ∈ (1,2)`, `γ = gammaOf W`.

| # | Used by | Exact form needed |
|---|---|---|
| T1 | S7-D (LDP lower, G2) | **Prop 1.7 (i),(ii)**: under `W.lawZ`, the increments `X(k)-X(k-1)`, `k ∈ ℤ` are independent; those with `k ≥ 1` are identically distributed, as are those with `k ≤ 0` (sealed: `thm_1_7_i`, `thm_1_7_ii`). One-sided bound `X(k)-X(k-1) ≤ -1` for `k ≥ 1` (LDP) and `≥ -1` (SDP) (`thm_1_7_iii`). |
| T2 | S7-D (G2) | **Thm 1.9 (1.15), LDP, for all k ≥ 1 and real x ≥ 1**: `∃ c₁ > 0, ∀ x ≥ 1, P(X(0)-X(-1) > x) ≥ c₁ x^{-dL/2}`. From (1.15) (`= c_L^+ k^{-dL/2} + o(k^{-dL/2})`, `c_L^+ > 0`) one gets it for `x ≥ x₀`; for `1 ≤ x < x₀` use monotonicity in `x` and `P(X(0)-X(-1) > x₀) > 0` (already positive by the asymptotic). A 30-line lemma in S7-D; no strengthening of Thm 1.9 is needed. |
| T3 | S7-C1 (G3) | **Thm 1.6 consumed through a sup functional**: for `X` as above, `∀ ε > 0, ∃ A > 1, ∀ k ≥ 1, P(max_{|l| ≤ k} |X(l)| ≤ A k^{2/d}) ≥ 1-ε`, `d ∈ {dL, dS}` (LDP: `d = dL`; SDP: `d = dS`). Derivation from `thm_1_6_*`: weak convergence of `k ↦ k^{-2/d} X(⌊k·⌋)` in the local-Skorokhod space `CadlagLocalZero`, the sup over `[-1,1]` is a continuous functional away from jump times (a.s. no fixed jumps, fclt design Section "no fixed jumps"), so tight for `k ≥ k₀(ε)`; finitely many small `k` by `|X(l)| ≤ ∑ |ξ|` finite a.s. Needs only the *existence* of the limit law (not its form). **Alternative that avoids Thm 1.6 for LDP**: BG25's Lemma 7.3 via positive-stable domination from T4 (upper tails of `X(0)-X(-1)`) and Prop 1.7. We choose the Thm 1.6 route (both XDP with one proof); the alternative is the fallback if the `sup`-functional continuity on `CadlagLocalZero` is costly (this is a risk R4). |
| T4 | S7-T, S7-C1 | **Thm 1.9 (1.14), (1.16) upper tails**: `∃ C, ∀ k ≥ 1, P(X(1)-X(0) < -k) ≤ C k^{-dL/2}`, `P(X(0)-X(-1) < -k) ≤ C k^{-dL/2}` (LDP), and `P(X(1)-X(0) > k) ≤ C k^{-dS/2}`, `P(X(0)-X(-1) ≷ ±k) ≤ C k^{-dS/2}` (SDP). Only the `≤ C k^{-α}` shape (from `= c k^{-α} + o(k^{-α})` and finiteness at small `k`). |
| T5 | S7-C2 (G7) | **SDP, Thm 1.9 (1.18) + `E[X(1)-X(0)] = 0` + Prop 1.7 (iii)**: the increments `X(k)-X(k-1)`, `k ≥ 1`, are i.i.d., `≥ -1`, mean zero, with upper tail `P(> k) = c_S k^{-dS/2} + o(·)`, `dS/2 ∈ (1,2)` (infinite variance). Consequence needed: `∀ε>0 ∃a>0 ∃k₀ ∀k ≥ k₀, P(min_{r ≤ k} X(r) ≥ -a k^{2/dS}) ≤ ε`. Two routes, both open at design level: (a) from sealed/frozen Thm 1.6 SDP (limit = spectrally positive stable of unbounded variation) one needs "0 is regular for `(-∞,0)`" for the limit, i.e. `P(inf_{[0,1]} Y ≥ -a) → 0` as `a → 0` (Rogozin/Millar-type, not in Mathlib; DLQG1's 4/3 case `CellSDPLowerConditional/Recursive` does it for the symmetric case only); (b) discrete: the right-half SDP walk is downward skip-free, so the first passage `τ_{-m}` satisfies `P(τ_{-m} = n) = (m/n) P(S_n = -m)` (hitting-time theorem), and one needs `P(τ_{-m} ≤ k) ≥ 1-ε` for `m = a k^{1/α}`, which requires a local-type lower bound, or the optional-stopping identity `m P(τ_{-m} ≤ k) = E[S_k 1{τ_{-m}>k}]`-type estimate with the stable domain of attraction. This is the least-defined analytic input of section 7 (risk R13). It is **not** supplied by any anchor of Thm 1.6/1.9 as stated; it must be derived from them plus new infrastructure. |
| T6 | S7-L6, S7-M | `W`-moment inputs only (σ_L, σ_R, μ, U sandwich): no Thm 1.6/1.9 input. |

Statement-level coupling (what the frozen Thm 1.6/1.9 statements must contain for §7 to be provable):
1. `thm_1_6_*` is stated for every measurable `X` that is a.s. the Busemann function (fclt design C1, `hB`), not for a specific
   construction; §7 applies it to `X ξ k := busemann ...` of `Zhat`-side (prop_1_8 anchors). Fine as is.
2. `thm_1_9` must give the tails for real `k ≥ 1` or integer `k ≥ 1` with `≤`/`<` (a conversion lemma is trivial).
3. A form with `limsup`-only asymptotics (`= o(k^{-α})`) would NOT suffice for T2 ("for all k ≥ 1"): positivity at finite k needs
   the argument in T2's row; with the paper's exact `c k^{-α} + o(k^{-α})` form, T2/T4 follow. Hence no strengthening of the
   frozen statements is needed.

## 4. Packet list

Rules: each packet at most about 1,500 lines, one owned directory/files, no packet edits Frozen, consumes only sealed anchors
+ own files + DLQG1 allowed set + Mathlib. All statement-bearing declarations are *anchors* written by the orchestrator in
`BipolarUniversality/Frozen/` once the author approves the Section 1 candidates; packets prove them (conditional helpers
use distinct names, rule 3). Sizes are estimated lines of Lean (DLQG1's counts in brackets are for triangulations only).

### 4.1 Section 7

| Packet | Content | Owned files | Depends on | Lines | Risk | Model |
|---|---|---|---|---|---|---|
| **S7-Z1** | Cell basics: `StageVtx`, `instQuiverStageVtx`, boundary predicates; `stage ξ 0 n`'s boundary lists as vertex lists; sub-map embedding `stage ξ 0 n ↪ stage ξ 0 n'` (quiver homomorphism, injective on vertices); `stageN` versions; monotonicity of `dist` under embeddings; a.s. all-vertices-reachable-from-`x_0` | `Internal/Section7/Cell.lean`, `CellEmbed.lean` | Frozen stage/KMSW, `QEmb` | 600 | low | Sonnet |
| **S7-Z2** | Live-vertex index: `σ^L_0, σ^R_0, σ^L_n, σ^R_n` as live counts (P5); identities (7.14), (7.27) as statements about `xk`; time characterisations of the four boundary edges for skip-up `KState` (P4 (i),(ii)); `τ_r = Ŝ_{τ̂_r^R}` (G12); boundary heights = walk values (used by S8-C) | `Internal/Section7/LiveIndex.lean`, `BdyTimes.lean` | S7-Z1, BGW26a Lemma 2.7/2.8/4.3 | 600 | medium (P5) | Sonnet |
| **S7-T** | Generic walk estimates: ladder-epoch tails `P(τ_{-m} > n) ≤ C m n^{-1/2}` (I1), `τ_{±r}/r²` tight, lower tail by Kolmogorov, Kolmogorov/Doob maximal bound with `σ ≤ 2 max|Z|+1` (I2), uniform in `r,n,A`; `∀ε ∃A ∀r` forms | `Infrastructure/Walk/LadderTails.lean`, `Maximal.lean` | `Fluct/Persistence`, `Renewal`, Mathlib `maximal_ineq` | 800 | medium (truncation for `n ≫ m²`) | Sonnet |
| **S7-A** | `def_1_10_wellDefined`, `def_1_10_prob`, `lemma_7_1_integrable`, `def_7_2_wellDefined`; Def 1.10/7.2 measure API (`MRight`, `MRightMarked` countable, sum of masses, telescoping `uJump`, marginal) | `Internal/Section7/Defs.lean`, `Lemma71.lean` | sealed `lemma_2_18`, `Fluct/{Ladder,Renewal,Wald}` | 500 | low | Sonnet |
| **S7-C1** | G3: sup-tightness of the Busemann function from `thm_1_6_{ldp,sdp}` (T3) with the sup functional on `CadlagLocalZero`; small-`k` reduction | `Internal/Section7/BusemannSup.lean` | `thm_1_6_*` (or conditional `thm_1_6_*_of_thm_1_9`, distinct name), fclt Skorokhod API | 500 | medium (R4) | Sonnet |
| **S7-C2** | G7: SDP `P(min_{r ≤ k} X(r) ≥ -a k^{2/dS}) ≤ ε` (T5), discrete route | `Internal/Section7/SdpRegular.lean` | `thm_1_7_*`, Thm 1.9 anchors, S7-T | 700 | **high** (G7) | Sonnet; **Fable candidate** if the Sonnet attempt fails |
| **S7-D** | G1 long-path lemma + LDP lower bound (BG25 7.1, 7.2) + the i.i.d. increment tail T2; `cor_1_12` lower half | `Internal/Section7/LongPath.lean`, `CellLdpLower.lean` | S7-Z1, S7-Z2, S7-T, T1, T2, `qGeod*`, `coalescence?`, `QEmb`/`HalfToPlaneAt` | 1,500 | high (G1 geometry; DLQG1 `LongPath*` is 1,615) | Sonnet (split into two if over 1,500) |
| **S7-E** | G5 LDP upper bound (BG25 7.3, 7.4): Busemann identities (7.15)-(7.17) for `M_{0,∞}` and `M_{n,∞}`, sign slip P8, boundary-length bound (I2), `X_n =d X`; `cor_1_12` upper half and assembly (`cor_1_12`) | `Internal/Section7/CellLdpUpper.lean`, `CellLdpUpper2.lean`, `Cor112.lean` | S7-Z1, S7-Z2, S7-T, S7-C1, S7-D | 1,500 | **high** (G5, [DLQG1 3,555]) | Sonnet; Fable fallback |
| **S7-F** | SDP lower cell: `cor_1_13` bullet 3 (BG25 7.5, 7.6) | `Internal/Section7/CellSdpLower.lean` | S7-Z1, S7-Z2, S7-T, S7-C2 | 500 | medium | Sonnet |
| **S7-G1** | G9 part 1: leftmost SDP geodesic from a live lower-boundary vertex, exit vertex on the upper boundary, suffix stays in `M_{n,∞}` (Lemma 2.13 + Remark 2.12), choice of `w` on the suffix; both Busemann identities (7.28) | `Internal/Section7/CellSdpExit.lean`, `CellSdpExit2.lean` | S7-Z1, S7-Z2, `qGeod*`, `coalescence?`, `lemma_2_13_*`, `lemma413_BR2_ae` | 1,500 | **high** (exit-map geometry) | Sonnet; Fable fallback |
| **S7-G2** | G9 part 2: Steps 1-3 of BG25 7.8 for SDP (boundary-length bound, sign slip, assembly of `cor_1_13` bullet 1); `cor_1_13` bullet 1 | `Internal/Section7/CellSdpUpper.lean`, `CellSdpUpper2.lean` | S7-G1, S7-T, S7-C1 | 1,500 | high | Sonnet |
| **S7-R** | G10: finite-map reversal correspondence (`KState` with edges reversed = stage map of the reversed walk with `Step.swap`/dual weights; root correspondence), both flavours `revDual` and `revRefl` (class-level, `U(ℓ)c^s∏ω^f` invariant) | `Internal/Section7/Reversal.lean`, `ReversalClass.lean` | S7-Z1, Frozen `Weights.dual`, `nuDual`, `Step.swap`, `Lemma 2.14` | 1,000 | medium-high (list bookkeeping on `KState`; DLQG1 `StageReversalPhi` 416 + `cellSdpRevCorr`) | Sonnet; **Fable candidate** if it fails |
| **S7-H** | `cor_1_13`: bullet 2 from bullet 1 by reversal for `W.dual` (all `W`), qualifiers out/in, lower/upper; final `cor_1_13` assembly of the three bullets with one `δ` | `Internal/Section7/Cor113.lean` | S7-G2, S7-F, S7-R | 300 | low | Sonnet |
| **S7-B** | Lemma 7.4: law (7.7) of the hat pair, a.s. totality, `A⁻¹r² ≤ #E ≤ A r²`; stopped h-transform, persistent boundary, `ẑ` | `Internal/Section7/HatPair.lean`, `HatPair2.lean`, `HatEdges.lean` | S7-A, S7-Z2, S7-T, `ZhatLawStop`, `Phat_forever_ge_frozen`, sealed `lemma_3_11` | 1,300 | medium-high | Sonnet; Fable only for (a)+(d) |
| **S7-L5** | Lemmas 7.5 and 7.7 (LDP upper, SDP lower for the hat cell) | `Internal/Section7/HatLdpUpper.lean`, `HatSdpLower.lean` | S7-B, S7-E (`cor_1_12`), S7-F, S7-T, S7-Z2 | 700 | low-medium | Sonnet |
| **S7-L6** | Lemma 7.6 (LDP lower for the hat cell): RN derivative, conditional law (7.44), Cauchy-Schwarz, sandwich `U` | `Internal/Section7/HatLdpLower.lean`, `HatLdpLower2.lean` | S7-B, S7-D (`cor_1_12` lower), S7-T | 1,300 | medium-high (G13; DLQG1 2,722) | Sonnet |
| **S7-P** | G15 planar separation: a directed path from the source to the upper boundary meets the left-boundary segment `J_r` (needs planarity of the finite stage map and of `M̂_{0,∞}`) | `Internal/Section7/PlanarSeparation.lean` + `PlanarSeparation2.lean` | S7-Z1, `QEmb`, `lemma_2_13_*`, Frozen path/boundary predicates | 1,000 | **very high** (Jordan-type argument in a combinatorial map; DLQG1 `BoltzmannSDPUpperCutCrossing/...` ~1,500) | **Fable** (first attempt) |
| **S7-L8** | Lemma 7.8 (SDP upper for the hat cell): Step 1 with `cor_1_13` bullet 1, S7-P, Step 2 reversal+reflection coupling on the marked pair | `Internal/Section7/HatSdpUpper.lean`, `HatSdpUpper2.lean` | S7-B, S7-G2 (`cor_1_13`), S7-P, S7-R (`revRefl`), S7-T | 1,500 | high (G15, coupling) | Sonnet; Fable fallback |
| **S7-M** | `cor_7_3`, `cor_1_11` assembly: transfer lemma (law of hat pair = `uTiltedLaw`), isomorphism invariance of the three events, marginalisation, `dP̃/dP ≤ M²` | `Internal/Section7/Cor73.lean`, `Cor111.lean` | S7-A, S7-B, S7-L5, S7-L6, S7-L8 | 500 | low-medium | Sonnet |

Section 7 total: about 16,700 lines (S4 estimate 13-20k), 19 packets.

### 4.2 Section 8

| Packet | Content | Owned files | Depends on | Lines | Risk | Model |
|---|---|---|---|---|---|---|
| **S8-A** | `DiagWeights` basics: `IsProbabilityMeasure D.nu`, `DiagWeights.exists` (witness `ω⁰_{2,2}=1`), `sigmaL > 0`, `c ∈ (0,1)`, shift invariance of `D.lawZ`, a.e. support of steps (`x = y` for every face step) | `Internal/Section8/DiagWeights.lean` | Frozen `Step`, `lawZ` pattern | 400 | low | Sonnet |
| **S8-B** | Lemma 8.1 (graded completed map; induction on `stage`; passage to the infinite map) | `Internal/Section8/Graded.lean`, `Graded2.lean` | S8-A, S7-Z1, `Internal/KMSW/Inv.lean` | 700 | medium (list bookkeeping) | Sonnet |
| **S8-C** | Lemma 8.2 (`diam_L = diam_S = 1 + drawup`) from heights and boundary-height identification | `Internal/Section8/Diam.lean` | S8-B, S7-Z2 | 700 | medium | Sonnet |
| **S8-D** | Prop 1.14: 1-d (or degenerate planar) Donsker for `L⁰`, continuity of `maxDrawup` on `ContPath`, Slutsky step | `Internal/Section8/Prop114.lean`, `Infrastructure/Walk/Donsker1d.lean` (only if needed) | S8-A, S8-C, `Infrastructure/Walk/Donsker/*`, `Brownian/Wiener` | 600 | medium (R6) | Sonnet |

Section 8 total: about 2,400 lines. Grand total about 19,100.

### 4.3 Order and parallelism (at most two subagents at once)

Wave 1 (independent of other fronts' frozen statements, generic): **S7-Z1**, **S7-T**, **S7-A**, **S8-A**.
Wave 2: **S7-Z2**, **S7-R**, **S8-B**, **S7-C2** (needs Thm 1.9 anchors in conditional form).
Wave 3: **S7-D**, **S7-C1** (needs `thm_1_6` conditional), **S7-B**, **S7-P** (Fable).
Wave 4: **S7-E**, **S7-F**, **S7-G1**, **S8-C**, **S8-D**.
Wave 5: **S7-G2**, **S7-L5**, **S7-L6**, **S7-H**.
Wave 6: **S7-L8**, **S7-M**.
Critical path: Z1 -> Z2 -> D -> E -> L5/L6 -> M (and Z1 -> P -> L8 -> M, with G1 -> G2 -> H). Realistic elapsed: 7-9 packet rounds.
The five **hard** packets (Fable candidates, one at a time): S7-P (planar separation), S7-C2 (G7), S7-E (G5), S7-G1 (exit map), S7-R (reversal).
Cor 1.12 and Cor 1.13 (cells) can be sealed independently of the hat-cell lemmas; the hat-cell part (S7-B, L5, L6, L8, M) needs
them. Cor 1.11 and Cor 7.3 are the last anchors.

### 4.4 Anchor candidates for the freeze (order of freezing)

`def_1_10` (laws and `def_1_10_wellDefined`, `def_1_10_prob`; the defs `MRight`, `leftTilted*` are *definitions*, frozen with their consumers),
`lemma_7_1_integrable`, `def_7_2_wellDefined`, `cor_1_12`, `cor_1_13`, `lemma_7_4_law`, `lemma_7_4_edges`, `lemma_7_5`,
`lemma_7_6`, `lemma_7_7`, `lemma_7_8`, `cor_7_3`, `cor_1_11`, `lemma_8_1`, `lemma_8_2`, `prop_1_14` (+ the definition files
`StageVtx`, boundary predicates, `hatTauR`, `ulVtx`, `zHatIdx`, `HatPairIs`, `DiagWeights`+`nu`+`lawZ`+`sigmaL`, `diamL`, `diamS`, `drawupMax`,
`maxDrawup`, `IsRightBdyVtx`). One public declaration per Frozen file: the helper defs each get their own file.
`lemma_7_1_integrable` and `def_7_2_wellDefined` are "well-definedness" anchors (S4 Section 6 list).

## 5. Risks and open questions

### 5.1 Risks

- **R1 (P5, live vertices).** Every "count the boundary vertices" step of BG25 inherits the live-vertex indexing. The identity of
  `x_k` with the `k`-th *vertex with an outgoing edge* must be stated in S7-Z2 and used consistently in S7-D/E/G. Mitigation: statements are
  about `xk` (live-indexed already) and S4's repair (`σ^L_0 = #{k ≥ 0 : τ_{-k} ≤ n}`).
- **R2 (planar separation).** S7-P (G15) is the least-understood geometry: a Jordan-curve-type statement for a finite
  `DirectedMapWithMissing`. DLQG1 has about 1,500 lines for triangulations, but it uses triangle-specific facts (face degree 3) in the
  outer-corner step. General faces may need the "faces are directed cycles of two paths" structure of bipolar maps (Lemma 2.13-type facts of
  BGW26a). Fable first; fallback is to restructure Lemma 7.8 to the exit-vertex argument of `CellSDPUpper*` (no separation lemma).
- **R3 (G5/G9 size).** The `CellLDPUpper*`/`CellSDPUpper*` ports are 3,500 + 6,000 lines in DLQG1. Our estimate (3,000 for both) assumes
  the Busemann Section-4 machinery (`QEmb`, `RestrQ`, `OutClosed`, `HalfToPlaneAt`, `lemma413_BR2_ae`) removes the triangulation-specific
  seam/oscillation geometry. If not, S7-E and S7-G1 each grow to two packets (total 21-22k lines).
- **R4 (Thm 1.6 consumption).** T3 needs a continuous sup functional on `CadlagLocalZero`. If this is costly, use BG25 Lemma 7.3
  (positive-stable domination from T4 + Prop 1.7) for LDP, and for SDP the same tightness from T4 alone via the Doob-Kolmogorov bound for
  skip-free walks. Decision at the design review of the fclt front.
- **R13 (G7, SDP regularity of 0).** T5's discrete or limit-process route is research-level micro-mathematics (S4 G7: L). If neither route is
  achievable, the alternative is to weaken the *use* but not the statement: Lemma 7.6 of BG25 needs only a lower bound `P(∃ r ≤ k : X(r) ≤ -A^{-1/2} k^{2/dS}) ≥ 1-δ/2`,
  which is equivalent to T5. An author-level fallback is a paper-fidelity flag (the paper's proof is "the limit has probability zero to stay positive", i.e. route (a)).
- **R5 (a.s. conventions).** All statements are "for all `n ≥ 1`" and `∀ε ∃A ∀r` with explicit `1 < C`; a.s. properties used inside (existence
  of geodesics, finiteness of ladder epochs) are carried as `∀ᵐ ξ` in helpers, and only the final probability is stated in anchors. Measurability
  of the events (needed for `W.lawZ.real {…}`) is not an issue for `Measure.real` but is for the final inequalities: each event must be
  shown `NullMeasurableSet` (or the inequality is stated with `μ.real` of a possibly non-measurable set and proved via outer-measure bounds, which
  is stronger: `real` of a non-measurable set is still `≥` of a measurable subset). Prefer the outer-measure route; no measurability lemmas for
  `XDPKind.dist`-events are then needed.
- **R6 (Prop 1.14 Donsker, degenerate covariance).** The Busemann Donsker (`Infrastructure/Walk/Donsker`) is planar with covariance of
  `(L,R)`; for `Ω⁰` we have `ρ = -1`. If the lemma assumes `|ρ| < 1`, add a 1-d corollary. S8-D carries it.
- **R7 (`diamS` convention).** `diamS` takes the sup over finite SDP distances. If the author wants "diameter among connected pairs", this is what is
  stated. For `Ω⁰` (graded) all pairs `x ≤ y` that are connected have `LDP = SDP`; Lemma 8.2 holds as stated.
- **R8 (Cor 1.12 lower bound with `⊥`).** `∃ x y, bound ≤ LDP x y` with `LDP : WithBot ℕ∞`; the cast `ℕ → ℕ∞ → WithBot ℕ∞` of the bound
  must be monotone-compatible; verified by elaboration, the proof carries a short cast lemma.
- **R9 (frozen `Weights` docstring numbering).** Cosmetic (Section 1.6); it does not affect any statement.
- **R10 (probe stand-ins).** The statements depend on the fclt front's `gammaOf`, `dL`, `dS`. They are the same formulas as in
  fclt-design.md C1; if that design changes (for example `γ` replaced by `rho` as the parameter), the §7 anchors change textually only.
- **R11 (name clashes).** New global names listed in Section 0.1 (`StageVtx`, `MRight`, `MRightMarked`, `DiagWeights`, `hatTauR`, `zHatIdx`, `ulVtx`, `HatPairIs`,
  `leftTiltedLaw`, `uTiltedLaw`, `uJump`, `diamL`, `diamS`, `drawupMax`, `maxDrawup`, `IsLowerBdyVtx`, `IsUpperBdyVtx`, `HasOutEdge`, `HasInEdge`, `IsLRHeadVtx`, `IsLRBdyVtx`,
  `IsRightBdyVtx`): grep over `BipolarUniversality`, `bipolarbusemann` and `DirectedDistances` found no clash (2026-12-07); they were not checked against the final names of other fronts. Names such as
  `StageVtx`, `IsLowerBdyVtx`, `MRight` should be reserved in `PROVENANCE.md`/the name registry before the freeze (hard rule 12).
- **R12 (instance on `StageVtx`).** `Quiver (StageVtx s)` is a local-purpose instance; if the S7 anchors are imported together with Busemann's
  `instQuiverVtx`/`instQuiverHalfPlane` there is no clash (different types). Verified in the probe `Lemma74.lean` which imports both.

### 5.2 Questions for the author packet

1. **Cell as a quiver.** Accept `StageVtx s` + `instQuiverStageVtx` (vertices `< nv`, non-missing edges) as the formal `M_{0,n}` for Cors 1.12, 1.13?
   Vertices with no non-missing edge (isolated) are included; they affect only `LDP = -∞` pairs, and Cor 1.12's sup. (Recommended: yes.)
2. **Cor 1.13 boundary reading.** Confirm: lower boundary = vertices of `LL ++ LR`, upper = vertices of `UL ++ UR`; bullets 1 and 2 with the qualifier "has an
   outgoing (incoming) non-missing edge"; bullet 3 source = tail of edge `0` and the right boundary = heads of `LR` (`IsLRHeadVtx`).
   (`review/approvals/next-packet-pending.md`.)
3. **Joint statement of Cor 1.11 / Cor 7.3 / Cor 1.13.** Accept one `∃ C, 1 < C ∧ ∀ r, ...` for the conjunction of the bullets (as the paper states "with probability ≥ 1 - δ" for all
   three together), rather than three separate `C`s? (Equivalent by `δ/3` and `max C`; the joint form is the literal reading.)
4. **Cor 1.11's third bullet over all representatives** (`∀ M : Rep …, Quotient.mk … = m.2.2 → …`) vs. a chosen representative. Recommended: all (literal for iso classes).
5. **Lemma 7.4 at the quadrant-walk level** (law `μ` with `IsQuadrantLaw W 0 μ`), no `Zhat`: accept, versus stating it for the `Zhat` of `W.lawZ` (heavier import,
   more faithful to "M̂_{0,∞}")? The two are equivalent by the sealed `isQuadrantLaw_Phat`.
6. **`hatTauR` and `HatPairIs`** as the formalisation of `τ̂_r^R`, `(M̂(r), ẑ(r))`: accept. `zHatIdx` is `sSup` of the UL indices lying on the left boundary of the quadrant map (the paper's "last vertex in directed order").
7. **Section 8 weights.** Accept the new structure `DiagWeights` (fields (1.3), (1.4) verbatim, `diag` instead of `nonDiag`, no (1.5)) with its own `nu`, `lawZ`, `sigmaL`, versus
   weakening the Frozen `Weights` (rejected: sealed). Confirm the choice `ω⁰` indexed on `ℕ+ × ℕ+` with `ω⁰_{a,b} = 0` for `a ≠ b`.
8. **Prop 1.14 form.** Convergence in distribution of `diam/√n` to `σ_{L⁰} sup_t (B_t - inf_{s ≤ t} B_s)`, both for `diam_L` and `diam_S`, with `B` the coordinate process of Wiener measure
   on `ContPath`. Accept (E-2 respected), and `σ_{L⁰}` computed from `ν⁰` via the variance of the horizontal step (equals `D.sigmaL`)?
9. **Thm 1.6 consumption (R4).** OK to consume Thm 1.6 through the sup functional (T3) rather than the BG25 stable-domination route? (Technical; the orchestrator can decide if the fclt front agrees.)
10. **Packet-level approvals.** Fable for S7-P and (if needed) S7-C2; split S7-E/S7-G1 into two packets if R3 materialises.

## 6. Reproduction

```bash
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
cd ~/bipolar-universality
lake env lean .lake/probes/s7/Def110.lean   # also Cell, Cor111, Lemma74, Sec8 (all elaborate; `sorry` warnings only)
```

The probes were deleted after copying (Sections 1.1-1.5 are the elaborated text; `Cor111.lean` and `Lemma74.lean` additionally carried the
`MRight`/`MRightMarked`/`uTilted*` and `StageVtx` blocks reproduced in 1.1-1.2, and the stand-in fclt defs of Section 1.0). To re-elaborate, paste Sections 1.0-1.5
into one `module` file with the imports listed in the probe headers: `BipolarBusemann.Frozen.Anchors.lemma_2_18`, `...Infinite.{Weights_U,stage,leftBdyVtx,endId,Vtx,instQuiverVtx}`,
`...Maps.{instMeasurableSpaceMnlr,IsSourceV}`, `...Geodesic.{XDPKind_dist,geodLen_opt}`, `...Diffusive.Weights_rho`, `...Quadrant.IsQuadrantLaw`, `...KMSW.KReps`,
`...Walk.{Weights,Step,Step_vec,instMeasurableSpaceStep,Zwalk}`, `BipolarBusemann.Infrastructure.Brownian.Wiener`, `DirectedDistances.PlanarMap.GeneralEndpointGeodesic`.

## Orchestrator adjudication (2026-12-07)

- **Anchors.** The §7 frozen anchors are Def 1.10 (well-definedness and probability), Def 7.2 (well-definedness),
  Cor 1.11, Cor 1.12, Cor 1.13, Cor 7.3, and Lemma 7.1 (7.4). Lemmas 7.4–7.8 are graph nodes, not anchors: they
  are proof steps of Cor 7.3, so the author approves fewer declarations. §8: `DiagWeights` (definition),
  Lemma 8.1, Lemma 8.2, Prop 1.14. Questions 5, 6, 9 and 10 are therefore internal (orchestrator) decisions.
- **AUTO-12.** Joint statements (one C per δ) for Cors 1.11, 1.13 and 7.3: the literal reading of "with probability
  at least 1 − δ the following is true". Cor 1.11 bullet 3 is stated over every representative (the statement is
  invariant under isomorphism).
- **Author packet** (with the exact Lean text): `StageVtx` as the formal M_{0,n} (Q1); the Cor 1.13 boundary reading
  (Q2, already queued); `DiagWeights` for §8 (Q7); the Prop 1.14 form with `maxDrawup` (E-2) and σ_{L⁰} from ν⁰ (Q8).
- **T5 / R13 (SDP regularity) — elementary route to try first.** For SDP the increments of X on k ≥ 1 are ≥ −1
  (Prop 1.7(iii)), so X|ℕ is skip-free downward. The event {min_{r≤k} X(r) ≥ −n} with n = ⌈a k^{2/d_S}⌉ is
  {T_{−n} > k}, where T_{−n} is a sum of n i.i.d. copies of T_{−1}. A tail bound P(T_{−1} > t) ≤ C t^{−2/d_S}
  (from the Thm 1.9 tails via the skip-free/Kemperman structure, or via the Laplace expansion of Prop 2.3) plus
  truncation and a union bound gives P(T_{−n} > k) ≤ C' a, which is ≤ ε for small a. No stable-process regularity
  is needed. Packet S7-C2 starts with a short design check of this route.
- **Fable** stays reserved for S7-P (planar separation) after a Sonnet attempt, per the project policy.
