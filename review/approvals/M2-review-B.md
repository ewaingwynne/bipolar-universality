# M2 statement review, scope B (§7 and §8): Defs 1.10/7.2, Lemma 7.1, Cors 1.11/1.12/1.13/7.3, §8 (Lemma 8.1, 8.2, Prop 1.14)

Reviewer: fresh independent auditor (brief `briefs/M2-review.md`). Sources: PDF pp. 4-5, 10-11, 15, 23-24, 72-81 read as images;
dependency read in `.lake/packages/bipolarbusemann/BipolarBusemann/Frozen/**`; all 42 draft files read in full. Scratch dir
`.lake/probes/review-B/` (deleted at the end). The scope tree was not modified.

## Verdict summary

All declarations in `.lake/probes/surfaceB/ORDER`: **ACCEPT**. No blocker, no major finding. Four minor/FYI items (M1-M4 below).
No replacement Lean text is needed.

| Declaration | Verdict |
|---|---|
| MRight, instMeasurableSpaceMRight | ACCEPT |
| leftTiltedMass, leftTiltedTotal, leftTiltedLaw | ACCEPT |
| MRightMarked, instMeasurableSpaceMRightMarked | ACCEPT |
| uJump, uTiltedMass, uTiltedTotal, uTiltedLaw | ACCEPT |
| StageVtx, instQuiverStageVtx | ACCEPT (author item S7-Q1 stands) |
| IsLowerBdyVtx, IsUpperBdyVtx, HasOutEdge, HasInEdge | ACCEPT (Def 3.2 reading, as queued) |
| IsLRHeadVtx | ACCEPT (see 1.3: inclusion of x_1 is forced) |
| IsRightBdyVtx | ACCEPT |
| DiagWeights, DiagWeights.c / nuMass / nu / lawZ, both probability instances | ACCEPT |
| DiagWeights.sigmaL | ACCEPT |
| diamL, diamS, drawupMax, maxDrawup | ACCEPT |
| def_1_10_wellDefined, def_1_10_prob, def_7_2_wellDefined | ACCEPT |
| lemma_7_1_integrable | ACCEPT (M1) |
| cor_1_12, cor_1_13 | ACCEPT |
| cor_1_11, cor_7_3 | ACCEPT |
| lemma_8_1, lemma_8_2 | ACCEPT |
| prop_1_14 | ACCEPT |

## Evidence beyond reading (all run in `.lake/probes/review-B/`, using the scope's `_out` oleans)

* `KState`/`stage` are computable, so I ran them. Reimplemented diamL/diamS (longest/shortest finite distance over ids `< nv`
  in the quiver of present edges) and `D_n`: **Lemma 8.2 as stated agrees on 7,500 random diagonal step words** (3 face types,
  `n = 0..24`, including `n = 0`). Using the second coordinate `R⁰` instead of `L⁰` in `D_n` fails on 4,508 of 4,800
  words, so the choice `.1` in `drawupMax` is load-bearing and correct.
* On 4,800 random general words: `edge 0 = ⟨0,1,false⟩`, `LR.head? = some 0`, every `LR` edge is present, and every head of an `LR`
  edge is reachable from vertex 0 by present edges. On 4,350 random general words (54,674 lower-boundary vertices with an
  outgoing edge) bullets 1 and 2 of Cor 1.13 are always qualitatively satisfiable (finite SDP to some upper/lower boundary vertex
  exists), so the `LL ∪ LR` / `UL ∪ UR` reading is not structurally falsified.
* `DiagWeights` witness elaborated (axioms: propext, Classical.choice, Quot.sound only): `ω₂,₂ = 1`, all other weights 0, `η = 1/2`.
  Fields `diag`, `sum_left`, `sum_right`, `moment` all proved (`tsum_eq_single (2,2)`, `ENNReal.rpow_lt_top_of_nonneg`).
  Then `c = 1/2`, `ν⁰ = ½δ_{(1,-1)} + ½δ_{(-1,1)}`, `σ_{L⁰} = 1` (simple random walk). So `DiagWeights` is inhabited, and the drafter's
  witness is correct.

## 1. Cor 1.12 / 1.13 (PDF p. 11)

1.1 `stage ξ 0 n = stageN (shiftSeq ξ 0) n` runs `KState.step` on `ξ 1, …, ξ n`, starting from `KState.init`; this is KMSW
(Def 3.3, PDF p. 24) applied to `Z|[0,n]` (increments `Z(j) − Z(j−1)`, `j = 1..n`). So `stage ξ 0 n` is M_{0,n} including the
initial edge λ_0. The event is a cylinder in `ξ 1..ξ n`, hence measurable, and `.real` is the true probability (not an outer
measure).

1.2 Edge record 0 is λ_0 = (x_0 → x_1): `init.E = [⟨0,1,false⟩]`; no step ever rewrites a record except `E.set e {missing := false}` for
`e ∈ UR` (missing edges), and `stepFace`/`stepEast` only append. Hence `(stage ξ 0 n).edge 0 = ⟨0,1,false⟩` for all `n`; `x_0` is vertex 0.
Also `init.LR = [0]`, and `LR` is only extended by appending (`stepEast` case (b)) or left unchanged, so `LR` starts with edge 0 and
consists of present edges (checked by inspection of `stepEast`/`stepFace`, and numerically). The drafter's claim is right; it does not
need `KState.wf` (which is a Bool predicate, not used in the statement). `LR` is a directed path from x_0 (a new edge is appended to `LR`
only when `UR = []`, i.e. the active head equals the `LR` end), so all `LR` heads are reachable from x_0 and bullet 3 is not
satisfied through the "SDP = ⊤" convention.

1.3 `IsLRHeadVtx s v := ∃ e ∈ s.LR, (s.edge e).head = v` = {x_1, x_2, …}. This matches S4 Q3 / the queued reading ("on LR at index ≥ 1,
x_1 included"). The inclusion of x_1 is not just convenient but forced: for `n = 1` and first step `(−x, y)` (probability `1 − c > 0`),
`LR = [0]`, so the only `LR` vertices are x_0, x_1; if x_1 were excluded the event would fail with probability at least `1 − c`
for every `C`, contradicting the corollary for `δ < 1 − c`. With x_1 included, SDP(x_0,x_1) = 1 ≥ ⌈C⁻¹ n^{1/d_S}⌉ for small n and C > 1.
Worth stating in the author packet as the reason for the reading.

1.4 `⌈·⌉₊`/`⌊·⌋₊` reformulation. LDP/SDP values are in `ℕ ∪ {±∞}` (`WithBot ℕ∞`); casts `ℕ → ℕ∞ → WithBot ℕ∞` are order embeddings.
  * `a ≤ sup S` iff `∃ s ∈ S, ⌈a⌉₊ ≤ s` (S ⊂ ℕ∪{⊥,⊤}, `a > 0`; sup of a set of naturals is attained or is ⊤, which then contains
    arbitrarily large elements or ⊤ itself). Exact. Here `a = C⁻¹ n^{1/d_L} > 0`, so `⌈a⌉₊ ≥ 1` and `⊥` never witnesses it.
  * `sup S ≤ b` iff `∀ s ∈ S, s ≤ ⌊b⌋₊` (`b > 0`). Exact; `⊥` (no path) satisfies it, which is the correct convention; `⊤` never does.
  So (1.23) is exactly `∃ x y, ⌈C⁻¹ n^{1/d_L}⌉₊ ≤ LDP ∧ ∀ x y, LDP ≤ ⌊C n^{1/d_L}⌋₊`. Nothing vacuous: LDP(x,x) = 0 so `V ≠ ∅` gives a
  nonbottom sup; the lower bound needs a genuine long path.

1.5 Bullets of Cor 1.13. Bullets 1, 2: `SDP ≤ ⌊·⌋` fails for SDP = ⊤, so they are not vacuous through ⊤; the `∀ x … → ∃ y` form is the paper's. Bullet 3:
`⌈C⁻¹ n^{1/d_S}⌉₊ ≤ SDP(x_0, y)` is satisfied by `SDP = ⊤`, matching the paper's convention, but `y ∈ LR` heads is always reachable (1.2), so
this convention never helps. Boundaries: `IsLowerBdyVtx` = endpoints of `LL ++ LR` edges, `IsUpperBdyVtx` = endpoints of `UL ++ UR` edges, which is the
Def 3.2 reading (PDF p. 24: UL/LR are the present boundary edges, UR/LL the consecutive missing edges), per the queued author item. Joint
`∃ C` over the three bullets is AUTO-12 (literal reading).
`HasOutEdge`/`HasInEdge` are exactly "tail/head of a present edge" and agree with the paper's "outgoing/incoming non-missing edge".

1.6 Vertices and quiver: `StageVtx s = {v // v < s.nv}`; every id `< nv` is an endpoint of some record (each created vertex is an endpoint of
a new edge or missing chain), so this is V(M_{0,n}). `instQuiverStageVtx`: one arrow per present record with matching tail/head; this is the
quiver of non-missing edges (Def 3.1: missing edges are not edges). Multi-edges are separate arrows, as in the paper.

## 2. Cor 1.11 / 7.3 (PDF pp. 10, 75)

2.1 `geodLen? X c` is `some m` iff all XDP geodesics (a dart path from the source `s` to the sink `t` with `X.dist s t = length`) of
representatives of the class have the same length `m`; `X.dist` is the same `XDPKind.dist` on `mapQuiver` as in the other statements. So
`geodLen? ldp = some LDP(Source, Sink)`, `geodLen? sdp = some SDP(Source, Sink)`; `none` would make the bullet false (never occurs, Lemma 2.19), so
it is a genuine `∃ h` rather than a vacuous branch.

2.2 `IsRightBdyVtx M v := ∃ d, M.IsOuter d ∧ ¬M.missing d ∧ ¬M.tail d ∧ (dartTailVertex d = v ∨ dartHeadVertex d = v)` uses exactly the dart set of
the frozen `rightLen` (`IsOuter ∧ ¬missing ∧ ¬tail`, the edges with the external face on their right; `leftLen` is the `tail` variant), so the
"right boundary" is the one whose edge count is the `r` of `Mnlr n ℓ r`. Taking both endpoints of each such edge gives the vertex set of the right
boundary path (source and sink included). The source is `IsSourceV` (unique in a bipolar `Rep`, `IsBipolar.exists_source`).

2.3 Bullet 3 over every representative: the property is invariant under isomorphism (all ingredients are defined from the map structure), and every
class has a representative, so `∀ rep` is equivalent to the paper's statement about the map; it is not a strengthening in substance and not vacuous.
Every vertex of a finite bipolar map is reachable from the source, so SDP = ⊤ again never satisfies bullet 3 for free.

2.4 Law: `leftTiltedLaw` is the normalized discrete law on `MRight r` and, once `def_1_10_wellDefined` holds, a probability measure; the event
is a subset of a discrete space, so `.real` is exact.

## 3. Def 1.10 / 7.2 (PDF pp. 10, 74-75)

3.1 Weights: `leftTiltedMass = (ℓ+1) · c^n · weight ω` with `n = m.1`, `ℓ = m.2.1`: this is (1.22) exactly. `s(m) = n` of `Mnlr n ℓ r`
(the `Rep` lives on `Fin (2n)` darts, so `n` is the number of edges). `ℓ(m)` is the left-boundary length by `IsMnLR` (`leftLen M = ℓ`). `weight` is
∏ ω^{f_{a,b}} over non-external faces (with `0^0 = 1`, `weightRep`). `c = W.c = (1 + ∑ω)⁻¹ ∈ ℝ≥0∞`, positive and finite by (1.3). The normalizing
constant is `leftTiltedTotal`. Positivity of C̃_r: the path with `r` edges lies in `M_{r,r,r}`, has no inner face (weight 1), mass `(r+1)c^r > 0`;
so footnote 9 holds automatically and `def_1_10_wellDefined` is a true statement for every `W : Weights`, `r ≥ 1`.

3.2 Marked vertex: for `(m, z)` the left boundary is a simple directed path source→sink with `ℓ` edges (acyclicity), hence `ℓ + 1` distinct
vertices; `z ↦ j = ` distance to the sink along it is a bijection onto `[0, ℓ]` = `Fin (ℓ+1)`. Bipolar maps are rigid (S1-P3), so pairs up to
isomorphism are exactly `(class, j)`. `MRightMarked r = Σ n ℓ, Mnlr n ℓ r × Fin (ℓ+1)` projections used in `uTiltedMass` are correct
(`p.1 = n`, `p.2.1 = ℓ`, `p.2.2.1 = m`, `p.2.2.2 = j`). The paper's convention in (7.7) is distance to the **sink** (PDF p. 75); the Lean text uses the same.

3.3 `uJump W j = U(j) − U(j−1)` with `U(−1) = 0`: `j = 0` gives `W.U 0 = 1` (the `k = 0` term). `W.U : ℝ≥0 → ℝ≥0∞`, `U(x) = ∑_k P(H_k ≤ x)` under
`lawN` with `ladderT`/`ladderH` the strict descending ladder process (7.1) (`T_{k+1} = min{j > T_k : L(j) < −H_k}`, `H_k = −L(T_k)`). Since the `H_k`
are strictly increasing integers, `U(x) ≤ x + 1 < ⊤`, so truncated `ℝ≥0∞` subtraction equals the real difference (`U` is nondecreasing). Exact.
Positivity of C_r: the path with `r` edges and `j = 0` has mass `1 · c^r > 0`. Finiteness: from (7.6) and Lemma 7.1 (statement is the paper's).

## 4. Lemma 7.1, (7.4) (PDF pp. 73-74)

`tauR r ξ = inf {n ≥ 1 : R(n) = −r}` in `ℕ∞` with `Zwalk ξ n = ∑_{k ∈ (0,n]} (ξ k).vec` and `.2 = R`; `eventR r = {∀ n ≤ τ, 0 ≤ L(n)}` (all `n` if
`τ = ⊤`). `cond W.lawZ (eventR r)` is `P(·|E)`; the integrand `(L(τ) + 1).toNat` equals `L(τ) + 1 ≥ 1` on `E`, and the only place where `.toNat` of
`τ = ⊤` could differ is a null set (τ < ∞ a.s.; also immaterial for finiteness). So `∫⁻ … < ⊤` is exactly `E[L(τ) + 1 | E] < ∞`. (7.3) is the sealed
`BipolarBusemann.lemma_2_18` (checked: it gives `0 < P(E) < 1` and the law of `runSteps (walkPrefix ξ (k−1))`).
M1 (minor): the anchor alone does not assert `P(E) > 0`; for `P(E) = 0` the integral would be trivially `0`. This is supplied by `lemma_2_18`, which
is available; no change needed, but any consumer of `lemma_7_1_integrable` must also use it.

## 5. §8 (PDF pp. 5, 15, 78-80)

5.1 `DiagWeights`: fields `moment`, `sum_left`, `sum_right`, `η`, `η_pos` are verbatim the frozen `Weights` ones, which are (1.3) (moment, PDF p. 5) and
(1.4) (two sums = 1); `diag : ∀ a ≠ b, ω a b = 0` replaces (1.5) as in Section 1.5. (Numbering note: in the PDF (1.3) = moment, (1.4) = sums,
(1.5) = non-diagonal; the sealed `Weights` docstring says "`nonDiag` is (1.3)", a stale label there, harmless and out of scope.) The paper has
`η ∈ (0,1)`; the Lean `η > 0` is equivalent (decrease η; `a ≥ 1`) and follows the sealed convention.
`H ≠ ∅` and `h ≥ 2` possible follow from (1.4) (S4 Q6).

5.2 `nuMass`: `east ↦ c`, `face x y ↦ c ω_{y+1,x+1}`; on the diagonal `x = y = h` this is `c ω_{h+1,h+1}` = (1.25), and for `x ≠ y` it vanishes. `c = (1 + ∑_{a,b} ω)⁻¹`
equals `(1 + ∑_h ω_{h,h})⁻¹` by diagonality. Total mass 1 (proved in the instance; finiteness of `∑ω` from `moment` since `a^{2+η} + b^{2+η} ≥ 2`).

5.3 `sigmaL = √Var_{ν⁰}(first coordinate of the step)`; (1.7) is `σ_L = √Var(L)` for `(L,R) ∼ ν`, and `Step.vec.1` is `L` (`east ↦ +1`, `face x y ↦ −x`).
Mathlib's `variance` is used on a discrete space (finite by (1.3)); `E[L⁰] = 0` by (1.4) so this is the centered variance.

5.4 `diamL`, `diamS`: exactly the two displays above (1.26): LDP sup over all pairs with `−∞` (`⊥`) for no path; SDP sup over pairs with finite value (`ℕ∞`-valued, `⊤` for
no path, the dependency's `sdp` is never `⊥`). `unbotD 0` is harmless since SDP is never `⊥`. The sups are nonempty (x = y gives 0).

5.5 `drawupMax ξ n = max_{t ≤ n} (L⁰(t) − min_{u ≤ t} L⁰(u))` with `L⁰ = (Zwalk ξ ·).1`, `Z⁰(0) = 0`: exactly `D_n` of Lemma 8.2 (PDF p. 79). `D_n ≥ 0` (t = 0), so
`(1 + D_n).toNat` is exact. Numerically verified (see top). `lemma_8_2` states a.s. for all `n` (including 0) both equalities; correct (E-1 touches only the proof).

5.6 `maxDrawup f = ⨆_{t ∈ [0,1]} (f t − ⨅_{s ∈ [0,t]} f s)` on `ContPath`: the functional of (1.26) with the E-2 correction. For a continuous `f` both the sup and the
inf are over compact sets of a continuous function, so the real `⨆`/`⨅` are the true ones (no junk value); the `D_n` convention uses `s ≤ t`, as here.

5.7 `Vtx ξ` with `instQuiverVtx`: vertices = endpoints of λ_j modulo `Glue`; arrows = times j with λ_j from v to w. These are all edges of M_{−∞,∞} (every KMSW step creates or
activates exactly the edge λ_j). `D.lawZ = infinitePi ν⁰` on increments. `lemma_8_1` is `∀ᵐ ξ ∂D.lawZ, ∀ x y p q, p.length = q.length`, which is the statement for M⁰_{−∞,∞}.

5.8 `prop_1_14`: `TendstoInDistribution` of `diamL/√n` and of `diamS/√n` (both ratios) to `σ_{L⁰} · maxDrawup`, under `(fun _ => D.lawZ)` and the target measure
`wienerMeasure` on `ContPath`. `wienerMeasure = wMeasure.map wPath`, the law of the glued Lévy–Ciesielski process `wB`, which the dependency proves is a
Brownian motion in Mathlib's `IsBrownianReal` sense (`isBrownianRealOn`, variance `min(s,t)`, `wB 0 = 0`, continuous paths): a standard BM. Mathlib's structure also asserts
`AEMeasurable` of every `X n` (a function of `ξ 1..ξ n` on a countable discrete product: true) and of the limit (true: continuous functional of continuous paths); both
are proof obligations of the anchor, not extra hypotheses. Convergence of the ratios as stated is (1.26); the limit is in `ℝ`, with `n^{1/2} = √n`.

## 6. Satisfiability

`DiagWeights` inhabited (see top; `ω₂,₂ = 1`). `Weights` is the sealed structure and non-vacuous by the dependency. `MRight r`, `MRightMarked r` are nonempty for `r ≥ 1`
(the `r`-edge path; any `j ∈ Fin (r+1)`). The `Set`s in Cors 1.11-1.13/7.3 are nonempty with positive probability under the respective laws (e.g. the one-edge path for `r = 1`;
numerics above for the cells).

## Findings

* **M1 (minor, Lemma 7.1).** See §4: statement is the literal (7.4); relies on `lemma_2_18` for `P(E) > 0`. ACCEPT as is.
* **M2 (minor, Cor 1.13 packet text).** Add to the author item: inclusion of x_1 in "right of λ_0" is forced (n = 1 counterexample to the strict reading, §1.3).
* **M3 (minor/optional, Def 7.2).** There is no `def_7_2_prob` anchor parallel to `def_1_10_prob`; it follows from `def_7_2_wellDefined` and `uTiltedLaw`'s definition, so it can be a graph node.
* **M4 (FYI, hygiene).** Docstring of the sealed `Weights` mislabels the field `nonDiag` as (1.3); the PDF has (1.3) moment, (1.4) sums, (1.5) non-diagonal. No effect on statements.

No statement is weaker than, or different from, the PDF beyond the AUTO/queued readings already adopted (AUTO-12 joint form and per-representative bullet 3; Def 3.2 boundaries;
`DiagWeights`; `maxDrawup` of E-2; σ_{L⁰} from ν⁰).
