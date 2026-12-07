# M0 survey: Busemann-project API for the universality paper

Read-only survey. Paper = /home/ewain/bipolar-universality/source/paper.txt (cited `paper.txt:Lx`).
Dependency = /home/ewain/bipolar-busemann (module prefix `BipolarBusemann`, Lean v4.36.0-rc2, Mathlib 9d581dff; new project pins ca90e81).
Paths below are relative to /home/ewain/bipolar-busemann/BipolarBusemann/ unless absolute.
Match codes: EXACT = usable as is; WRAP = thin wrapper needed; MISSING = to be built.
Caveat: signatures marked (verbatim) were copied from source; others are summarised from reading and should be re-checked with `#check` before freezing.

## 0. Project facts
- About 203k lines, 1,436 modules (RESULTS.md, FINAL-REPORT.md). Layers: Frozen/** (one declaration per file, bound by frozen-anchor-manifest.json), Internal/** (proofs), Infrastructure/** (generic probability/walk/Brownian), Internal/Anchors/* (providers: each anchor is `by exact BipolarBusemann.Internal.<name> ...`).
- Namespaces: everything in `BipolarBusemann`; internal sub-namespaces `Cor26`, `Thm25`, `QMap`, `Section4`, `Mirror`; frozen anchors `BipolarBusemann.<name>`, internal providers `BipolarBusemann.Internal.<name>`.
- Hypothesis-package patterns: `(W : Weights) (xdp : XDPKind)`; XDPKind = `ldp | sdp` selector (also `XDPKind.dist`); Busemann results quantify over ANY measurable version `X` with `hX : Measurable X` and `hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong ...`; quadrant results take `(μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ)`; plane results `(μ : Measure LocalMap) (hμ : W.IsPlaneLaw μ)`.
- Probability space: `W.lawZ : Measure (ℤ → Step) := Measure.infinitePi fun _ => W.nu` (Frozen/Walk). One-sided walk `Z|[n,∞)` is `shiftSeq ξ n : ℕ → Step` (shift by n, index 0 = increment ξ(n+1) in the paper's convention; check `shiftSeq` def in Frozen/Infinite before use). `W.lawN` is the ℕ-indexed analogue.
- Pitfalls (ERRATA.md, review/FINAL-REPORT.md): 
  - F7/R6: `HalfPlane ζ` is a `def` equal to ℕ; never put a global `Quiver ℕ` instance, use the provided instances for `Vtx`/`HalfPlane`, else instance-diamond failures (quiver trap).
  - sliceG/sliceH degeneracy: `sliceG` can be degenerate on non-geodesic input; do not assume faithfulness outside the stated hypotheses.
  - AUTO-31: a BallDet-style determinism statement is FALSE as stated; use the ball classes (`BallClass`, `x.ball r`) as in prop_4_1.
  - HGReindex/pinch finding: reindexing of H-G sides loses the pinch vertex; do not assume index-preserving.
  - `rho` is only proved to satisfy `rho^2 ≤ 1` (`rho_sq_le_one`); ρ ∈ (−1,0) is NOT proved. `sigmaL_pos` exists.
  - AUTO-7 claims a triangulation Weights example; only `exampleWeights` (ω_{2,3}=ω_{3,2}=1/3, Internal/LocalLimit/ConnectorExample.lean) exists.
  - Numbering permutation: Busemann paper's (1.3)-(1.5) are permuted relative to the new paper; map by content, not number.
  - Frozen files must not be edited; new project must add its own definitions under its own namespace.

## 1. Weights and standing assumptions (items 1, 9)
| paper | Lean | file | match |
|---|---|---|---|
| Ω, assumptions | `structure Weights` fields `ω η η_pos nonDiag sum_left sum_right moment` | Frozen/Walk/Weights*.lean | EXACT |
| c, ν | `Weights.c`, `Weights.nuMass`, `Weights.nu : Measure Step := Measure.sum fun s => W.nuMass s • Measure.dirac s` | Frozen/Walk | EXACT |
| Ω* | `Weights.dual`, `nuDual (μ) := μ.map Step.swap`, `Step.swap` | Frozen/Walk | EXACT |
| support I | `stepSupport` (Internal/LocalLimit/ConnectorSupport.lean); not a Frozen def | Internal | WRAP (re-export) |
| σ_L, σ_R, ρ | `Weights.sigmaL`, `Weights.sigmaR`, `Weights.rho` | Frozen/Diffusive | EXACT (values only; ρ range unproved) |
| γ (paper's exponent) | none | | MISSING |
| example instance | `exampleWeights` only | Internal/LocalLimit/ConnectorExample.lean | partial |
- `inductive Step | east | face (x y : ℕ)` (Frozen/Walk); `Step.vec`, `incr`, `partSum`, `walkPrefix`, `Zwalk`, `ZwalkN` give the ℤ-walk. Indices: Step sequences ℤ→Step / ℕ→Step; walk values ℤ×ℤ.
- `instIsProbabilityMeasureNu` gives `IsProbabilityMeasure W.nu`; lawZ is a probability measure via infinitePi.

## 2. Maps and KMSW (item 2)
- Finite maps: `Mnlr n ℓ r` (class space), `MLR`, `MAll`, `MapWM` (maps with missing edges), `weight W.ω c`, `faceCount`, `lawMn`, `lawMLR`, `massMn`, `massMLR` (Frozen/Maps). Four boundaries live in `KState` fields `UL, UR, LL, LR` (upper-left, upper-right, lower-left, lower-right) with `ulEntry, lrEntry, llEntry` (Frozen/Infinite) giving the limits as k→∞; `ulTimes/urTimes/lrTimes` for M_{a,·} in the plane.
- KMSW machine (Frozen/KMSW): `KState`, `KState.init`, `step`, `stepEast`, `stepFace`, `runSteps : List Step → KState`, `KIso`, `KReps`, `KSub`, `KSubDM`, `ConeWalk n ℓ r`, `IsConeWalk`, `coneEvent n ℓ r`, `eventR r`, `tauR r ξ : ℕ∞`. It is driven only by Step sequences, no `Weights`.
- Infinite maps: `stage ξ a k`, `stageN ζ k` (finite stage maps), `evLim`, `evLimBot`, `planeLim`; vertices `Vtx`, `HalfPlane ζ`; M_{0,∞} data `leftOutHalf/rightOutHalf/leftPathHalf/rightPathHalf/leftVtxHalf/ leftPathEdgesHalf/rightPathEdgesHalf` (all `Option`-valued, `none` = undefined), plane versions `leftOutPlane/leftPathPlane/rightPathPlane`; root/λ_n: `lamId`, `endId ζ i b`, `IsActiveEdge`; local maps `LocalMap`, `LocalMap.mirror`, balls `ballOfPlane/ballOfHalf/ballOfSub`.
- Conventions: Option for undefined; edge ids ℕ; plane edges identified with times ℤ; boundary edge counts ℕ+.

## 3. XDP and boundary vertices (item 3)
- `XDPKind` (ldp|sdp) with `XDPKind.dist`; `IsXDPGeodesic`, `IsLeftmostGeodesic`, `leftPart?`, `rightPart?`, `geodLen?` (ENat/WithTop-style ±∞ handled via `Option`/`geodLen?`; check the exact carrier before use), `IsBead`, `IsInfGeodesic`, `IsQMostGeodesic left X ζ' ... q` (left/right-most quadrant geodesic).
- β_0^L/β_0^R: `betaL ξ n k`, `betaR ξ n k` (Option ℤ times, k : ℕ+); `pathTimes ξ n`. β_0^V, β_{-1}^V: `leftPathHalf ζ n v` with v = x_0 resp. x_{-1}; vertices `leftVtxHalf ζ v k`.
- x_k, y_k, z_k: `xk ζ k : Option ℕ` (k : ℤ), `xEast, xWest, eastVtx, westVtx`, `yVtx ζ k`, `zVtx ζ k`. (y_k = leftVtxHalf ζ x_0 k, z_k = leftVtxHalf ζ x_{-1} k.)
- Paths that coalesce: `coalescence? p q : Option (ℕ×ℕ)` (Frozen/Quadrant) for (4.4).

## 4. Busemann (item 4)
Definitions (Frozen/Busemann): `IsBusemann`, `BusemannExists`, `BusemannAlong xdp K h0 ζ v U := ∃ u : ℤ → HalfPlane ζ, (∀ k ∈ K, v k = some (show ℕ from u k)) ∧ IsBusemann xdp K h0 u U`, `BusemannExistsAlong`, `Admissible`. U : K → ℤ.
Anchors (verbatim signatures):
```
theorem thm_1_6 (W : Weights) (xdp : XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, BusemannExistsAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))) ∧
    ∃ X : (ℤ → Step) → ℤ → ℤ, Measurable X ∧
      ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)
theorem thm_1_7_i   ... (X) (hX : Measurable X) (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    iIndepFun (fun (k : ℤ) (ξ : ℤ → Step) => X ξ k - X ξ (k - 1)) W.lawZ
thm_1_7_ii  same hyps : (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ξ => X ξ k - X ξ (k-1)) (fun ξ => X ξ 1 - X ξ 0) W.lawZ W.lawZ) ∧
                        (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ξ => X ξ k - X ξ (k-1)) (fun ξ => X ξ 0 - X ξ (-1)) W.lawZ W.lawZ)
thm_1_7_iii same hyps : ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, 1 ≤ k → (xdp = XDPKind.ldp → X ξ k - X ξ (k-1) ≤ -1) ∧ (xdp = XDPKind.sdp → -1 ≤ X ξ k - X ξ (k-1))
thm_1_7_iv  same hyps : ¬ ∃ c : ℤ, (W.lawZ.map fun ξ => X ξ 1).support = {c}
```
Prop 1.8 (Y : (ℤ→Step) → ℕ → ℤ, hY : Measurable Y, hB uses `BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0) (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)`):
```
prop_1_8_i   : iIndepFun (fun (k : ℕ+) (ξ : ℤ → Step) => Y ξ k - Y ξ ((k:ℕ) - 1)) W.lawZ
prop_1_8_ii  : ∀ k : ℕ+, IdentDistrib (fun ξ => Y ξ k - Y ξ ((k:ℕ)-1)) (fun ξ => Y ξ 1 - Y ξ 0) W.lawZ W.lawZ
prop_1_8_iii : ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ+, (xdp = ldp → Y ξ k - Y ξ (k-1) ≤ -1) ∧ (xdp = sdp → -1 ≤ Y ξ k - Y ξ (k-1))
prop_1_8_iv  : ¬ ∃ c : ℤ, (W.lawZ.map fun ξ => Y ξ 1).support = {c}
prop_1_8_v   : IndepFun (fun ξ (k:ℕ) => Y ξ k) (fun ξ (k:ℕ) => X ξ k) W.lawZ   (X, Y both Busemann versions)
prop_1_8_exists_y / _exists_z : a.s. BusemannExistsAlong along yVtx / zVtx, and ∃ measurable Y / Y₁ with BusemannAlong
prop_1_8_law_z : IdentDistrib Y₁ Y W.lawZ W.lawZ   (z-version has the law of the y-version)
```
- Y_{-1} of the paper = Y₁ (zVtx, from x_{-1}); its law equals Y's (prop_1_8_law_z).
- Canonical choice: YES internally. Internal/Section4/QBusLim.lean: `busLim X ζ k : ℤ := busAlong X ζ (eastVtx ζ) ((xk ζ k).getD 0) ((xk ζ 0).getD 0)` with `measurable_busLim_shift`; analogues `busLimY`, `busLimZ`. Frozen anchors are stated only for arbitrary measurable versions, so a WRAP (a.e.-uniqueness of the version: any two measurable versions agree a.s., from `BusemannExists`'s `∃!`) is needed to speak of "the" X, Y. Providers: `ae_thm16`, `ae_prop18_y`, `prop18_z_unconditional`.
- Walk-law g, h of X(1)-X(0), Y(1)-Y(0): only available as `W.lawZ.map fun ξ => X ξ 1 - X ξ 0` for a chosen version (supports: iii, iv). Explicit formulas are NOT in Lean (MISSING).

## 5. Lemma 3.5 (J-restricted KMSW) vs thm_2_5 / cor_2_6 (item 5)
Verbatim:
```
theorem thm_2_5 (n ℓ r : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) :
    (∀ w : ConeWalk n ℓ r, ∃! c : Mnlr n ℓ r, KReps (runSteps w.1) c) ∧
    (∀ c : Mnlr n ℓ r, ∃! w : ConeWalk n ℓ r, KReps (runSteps w.1) c)
theorem cor_2_6 (W : Weights) (n ℓ r : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (hP : 0 < W.lawZ (coneEvent n ℓ r)) :
    (∀ c : Mnlr n ℓ r, ProbabilityTheory.cond W.lawZ (coneEvent n ℓ r) {ξ | KReps (runSteps (walkPrefix ξ (n - 1))) c} = W.lawMn n ℓ r {c}) ∧
    0 < W.massMn n ℓ r ∧ W.massMn n ℓ r = W.lawZ (coneEvent n ℓ r) / W.c ^ (n - 1)
```
- Lemma 3.5 (steps restricted to a subset J of Step, giving maps with face types in J) is NOT an anchor and not stated. Derivable: the bijection `Cor26.coneEquiv` (Internal/KMSW/Cor26*.lean), `facePairs`, `weightRep_eq_of_kiso`, `lawZ_cyl` (cylinder measures of lawZ) give the weight formula for each cone walk; restricting the walk alphabet to J is restriction of the cone-walk set to J-valued walks, and bijectivity with the J-face subclass of Mnlr follows since `faceCount` is determined by the walk. Effort: moderate (a new file, no change to frozen). Needs W with ν restricted to J only through a second weight `Weights`-like object; cor_2_6 is not directly applicable because ν is not supported on J (use `cond` on {all steps ∈ J}).
- Namespaces: `BipolarBusemann.Thm25` (Internal/KMSW/Thm25{Iso,Cone,Main}.lean), `BipolarBusemann.Cor26` (Internal/KMSW/Cor26{Cyl,Faces,Weight,Census,Main}.lean), `QMap` (Thm25Final).

## 6. Prop 4.7 (item 6)
Quadrant half (verbatim):
```
theorem prop_3_7 (W : Weights) (μ : Measure (ℕ → Step)) (hμ : IsQuadrantLaw W 0 μ) (xdp : XDPKind) (left : Bool) :
    (∀ᵐ ζ ∂μ, (qSideMap left xdp true ζ 0).isSome ∧ (qSideMap left xdp false ζ 0).isSome) ∧
    IndepFun (fun ζ => qSideMap left xdp true ζ 0) (fun ζ => qSideMap left xdp false ζ 0) μ
```
M_{0,∞} half (Internal/Section4/Lemma45Done2.lean, NOT frozen; verbatim):
```
theorem lemma45 (W : Weights) (xdp : XDPKind) (left : Bool) (k : ℤ) :
    (∀ᵐ ξ ∂W.lawZ, (qSideMap left xdp true (shiftSeq ξ 0) k).isSome ∧ (qSideMap left xdp false (shiftSeq ξ 0) k).isSome) ∧
    IndepFun (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) k) (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) k) W.lawZ ∧
    (0 ≤ k → IdentDistrib (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) k) (fun ξ => qSideMap left xdp false (shiftSeq ξ 0) 0) W.lawZ W.lawZ) ∧
    (k ≤ 0 → IdentDistrib (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) k) (fun ξ => qSideMap left xdp true (shiftSeq ξ 0) 0) W.lawZ W.lawZ)
```
So Prop 4.7 = EXACT for the quadrant part (prop_3_7) and for M_{0,∞} (lemma45, usable via module import; wrap as needed). The geodesic is the leftmost/rightmost XDP geodesic of the half-plane map from x_k (`qGeod`, `qSideMap`, `sliceG`). `qSideMap left xdp side ζ k : Option LocalMap` (side=true is the left of the path).

## 7. §4 objects (item 7)
- τ: `tauK ζ k : Option ℕ` (Frozen/Quadrant), `tauZ/tau1Z` (Section4); `thetaX`; E^k_ij: MISSING (Prop 4.6 events not formalised; only tauK-based stopping `lemma_4_3_*`, `lemma_4_3_stopping`).
- M_{τ,∞}: `hatMap ζ`, `hatMap' ζ` (Frozen/Quadrant); M_{0,τ}: finite stage maps `stageN`/`pastOf`; P_{x_k}: the XDP geodesic `qGeod`.
- Lemma 2.19: `lemma_2_19_leftmost`, `lemma_2_19_rightmost` anchors. Prop 4.1 (verbatim): `prop_4_1 (W) (n : ℤ) : IndepFun (fun ξ => hatMap (shiftSeq ξ n)) (fun ξ => hatMap' (shiftSeq ξ n)) W.lawZ ∧ (∀ᵐ ξ ∂W.lawZ, (hatMap' (shiftSeq ξ n)).isSome) ∧ (∀ᵐ ξ ∂W.lawZ, ∃ x : LocalMap, hatMap (shiftSeq ξ n) = some x) ∧ ∀ μ, IsQuadrantLaw W 0 μ → ∀ r c, W.lawZ {ξ | ∃ x, hatMap (shiftSeq ξ n) = some x ∧ x.ball r = c} = μ {ζ | ∃ x, ballOfHalf ζ = some x ∧ x.ball r = c}`.
- Ladder times: `ladderT`, `ladderH`, `descTime`; renewal `Weights.U : ℝ≥0∞` and generic `renewalU` (`U_natCast`, `U_eq_renewalU`, `tendsto_renewalU_div_atTop`, Internal/Walk/Renewal.lean, Infrastructure/Walk/Fluct/Renewal.lean). Real-valued U needs `.toReal` wrapper.
- Conditioned walk P̂ and quadrant map: `IsQuadrantLaw W 0 μ`, `exists_unique_quadrantLaw` (anchor), `isQuadrantLaw_Phat`, `Phat_forever_ge_frozen`, `tsum_Phat_quadA_inter_quadB`, `conditionedLimitPath` (Frozen/Diffusive). Tauberian lemmas `real_tauberian_*` not verified in DLQG1 imports.
- Cut vertices: `CutVertex ζ v`, `firstCutIdx`, `firstBead`, `leftBdyVtx`. Also anchors lemma_3_6, lemma_3_14, lemma_4_7, lemma_4_12, lemma_3_11, prop_2_11_*.

## 8. §7 objects (item 8)
- Lemma 2.18 (verbatim): `lemma_2_18 (W) (r) (hr : 1 ≤ r) : (0 < W.lawZ (eventR r) ∧ W.lawZ (eventR r) < 1) ∧ (∀ ℓ n (c : Mnlr n ℓ r), cond W.lawZ (eventR r) {ξ | ∃ k, tauR r ξ = (k:ℕ∞) ∧ KReps (runSteps (walkPrefix ξ (k-1))) c} = W.c ^ n * (weight W.ω c : ℝ≥0∞) / W.lawZ (eventR r)) ∧ cond ... {¬ ∃ ...} = 0`. EXACT. (Provider Internal/KMSW/Lemma218Final.lean.)
- Boltzmann map law: `lawMLR`/`massMLR` give the finite-slice measures; the paper's Boltzmann law on M_r = ∪_ℓ M_{ℓ,r} is expressed only through the conditional law in lemma_2_18 (WRAP to a measure on `MAll`).
- Left-tilted map (Defs 1.10, 7.2) and (7.4) integrability: MISSING.

## 9. §8 (item 9)
- Needs `W : Weights`: `lawZ, lawN, nu, c, sigmaL, sigmaR, rho, U, lawMn, lawMLR, weight`, all anchors above. Need only Step sequences: `KState`, `runSteps`, `stage/stageN`, `shiftSeq`, `xk/yVtx/zVtx`, `leftPathHalf`, `qSideMap`, `hatMap`, `tauK`, `betaL/R`, `ConeWalk`, `coneEvent`, `eventR` (the latter takes W only for measure, not definition). So §8 can reuse KMSW machinery for a different step law; it must supply its own weights/step measure.
- Brownian/Donsker: AVAILABLE: `Infrastructure/Brownian/Wiener.lean` (`wB`, `isBrownianReal_wB`, `exists_wiener`, `ContPath`), `Infrastructure/Walk/Donsker/ConvWalk.lean` (`tendstoInDistribution_polyWalk`), `Internal/Walk/Donsker{,C}.lean` (`tendstoInDistribution_polyDiffusive`, planar diffusive walk with σ_L, σ_R, ρ), `Infrastructure/Walk/{IIDShift,StrongMarkov}.lean` (`iidLaw`, `IsCoordStoppingTime`, `strongMarkov_inter`, `iIndepFun_block`, `identDistrib_block`, `measurePreserving_shiftN`), `SkipFreeStepLaw`/`instSkipFreeStepLawNuMap`. MISSING: Skorokhod embedding, sup/inf functionals, heavy-tail FCLT (claimed in the PLAN from directed-distance-ust, unverified), γ and ρ ∈ (−1,0).

## 10. Cut vertices and reflection (item 10)
- `prop_3_3 (W) (μ) (hμ : IsQuadrantLaw W 0 μ) : ∀ᵐ ζ ∂μ, {v : ℕ | CutVertex ζ v}.Infinite`. EXACT.
- `lemma_2_14 (W) (μ μ' : Measure LocalMap) (hμ : W.IsPlaneLaw μ) (hμ' : W.dual.IsPlaneLaw μ') : μ.map LocalMap.mirror = μ'`. EXACT. Mirror toolkit in Internal/Mirror/*.lean (`lawMn_dual`, `lawMLR_dual`, `lawMnRooted_dual`, `lawZ_coneEvent_dual`, `mirrorClassEquiv`, `MirrorSel`, provider Internal/LocalLimit/Reflect.lean). `LocalMap.mirror` inverts rotation, keeps orientations.

## 11. Not in Lean (gap list)
γ; ρ ∈ (−1,0); triangulation Weights instance; Prop 4.6 and E^k_ij; Defs 1.10/7.2 left-tilted maps; (7.4) integrability; finite-cell orientation reversal; infinitude of β_0^V ∩ β_0^R in M_{0,∞}; Lemma 3.5 J-version (derivable); explicit g, h; Skorokhod/sup-inf functionals.
