# Audit AU-RE (post-seal): re-exports, Defs 1.10/7.2 theorems, Lemma 3.5, Section 1.4 examples

Auditor: fresh Sonnet. Commands run: `git diff 8a87e41 -U0 -- <anchor>` for all 26 files; manifest inspection (python);
`python3 -I tools/leanprobe.py abi MODULE DECL` for all 26 (every ABI sha256 equals the manifest `abi_sha256`);
`python3 -I tools/leanprobe.py axioms Frozen.Anchors.<n> BipolarUniversality.<n>` and `... BipolarUniversality.Internal.<n>`
(all 26 x 2: only `propext`, `Classical.choice`, `Quot.sound`); `python3 -I tools/leanprobe.py regions` (prefix/suffix hashes
match the manifest for the 14 re-export anchors; suffix hash `737c3b21...` identical everywhere);
`python3 -I tools/check_frozen_anchors.py --root . --manifest frozen-anchor-manifest.json` (GUARD OK);
`python3 -I tools/quiver_scan.py` (150 occurrences, 0 suspicious); transient probes (deleted) in `.lake/probes/AU-RE/`:
(1) a MetaM `#eval` comparing, for the 13 re-exports of [BGW26a] sealed anchors, the elaborated types with the dependency anchors
(`thm_1_6`, `thm_1_7_{i..iv}`, `prop_1_8_*`): all 13 pairs structurally equal (`==`) and defeq; (2) a composition probe: from
`example_triangulation` a `Weights`; `prop_1_5`/`prop_4_2_exists_y`/`prop_4_2_exists_z` supply `X, Y, Y1` with measurability and `BusemannAlong`,
and every frozen export of Props 1.7 and 4.2 and `prop_4_7` is applied to them at term level; Defs 1.10/7.2 and Lemma 3.5 applied at
`W` from the triangulation example; exact-type `example` for `prop_4_7`; `set_option pp.explicit true in #print BusemannExistsAlong`
(shows `@BusemannExists (HalfPlane ζ) (instQuiverHalfPlane ζ)`, the quiver of present edges: no mis-elaboration); (3) a sorry-free
proof that the positivity hypothesis of Lemma 3.5(2) is satisfiable for the real objects (`𝒥 = {east}`, `n = ℓ = r = 2`, any `W`:
`0 < W.lawZ (coneEvent 2 2 2 ∩ {all steps ∈ 𝒥})`, via `Cor26.lawZ_cyl` and `c > 0`). All probes compiled without errors.
Source read: `source/paper.txt` L255-330, L380-475, L535-566, L655-880, L1515-1560, L1580-1680, L1895-1915, L4600-4770 and PDF
pp. 12-13, 26 (formulas for the examples checked against PDF text).

## Common findings

- Seal (all 26): state SEALED. The 14 re-export anchors (Props 1.5, 1.7 i-iv, 4.2 x9 incl. exists_y/exists_z/law_z/v, 4.7) have zero diff against
  `8a87e41` (sealed at freeze under AUTO-13 with a `by exact` provider). The 12 others (`lemma_3_5`, `def_1_10_*`, `def_7_2_*`, 7
  examples) differ from `8a87e41` only in the proof body (`by sorry` -> `by exact BipolarUniversality.Internal.<n> ...`, 1 line each; within
  `max_body_lines 3`, `max_body_bytes 240`).
- Binder tables (see per anchor). No project-owned Prop package or bundled predicate appears as a binder: `W : Weights` is the
  STANDING (1.3)-(1.5) structure of the dependency; `BusemannAlong xdp ...` hypotheses (`hB`) are the dependency's Definition 1.5/4.1 predicate
  (`BusemannAlong` = `∃ u, vertices exist ∧ IsBusemann`, `IsBusemann` = `U 0 = 0 ∧` the limit identity (1.12)/(4.4)), and `BusemannExistsAlong` includes
  the admissible sequence and `∃!` of the Busemann function, i.e. all of Definition 4.1 (1)-(2) (paper.txt L1580-1595).
- Measurable-version convention: Props 1.7 and 4.2 take `(X, hX : Measurable X, hB : a.s. X is the Busemann function)`. The paper says "let X be the
  Busemann function" and takes a measurable version for granted. The hypotheses `hX`, `hB` are satisfiable for every `W, xdp` because the sealed
  `prop_1_5` / `prop_4_2_exists_y` / `prop_4_2_exists_z` produce such versions (checked at term level in the composition probe). By `∃!` in
  `BusemannExists`, `X` is a.s. equal to the unique Busemann function, so the statement is about the paper's object. Binder bin: TYPING/CONVENTION (R4, AUTO-13, same as
  the dependency); not EXCESS.
- Definitions in the statements checked (body vs source): `leftTiltedMass = (ℓ+1) c^n ∏ω^f` (n = m.1 edges, ℓ = m.2.1), `leftTiltedTotal = ∑' m, mass`,
  `leftTiltedLaw = C⁻¹ • ∑ mass(m) δ_m` on discrete `MRight r = Σ n ℓ, Mnlr n ℓ r` (BODY_MATCH OK, matches (1.22), L540-558);
  `uJump j = U(j) - U(j-1)` with `U(-1)=0`, `U(0)=1`, `Weights.U x = ∑_k P(H_k ≤ x)` (7.5), `uTiltedMass = uJump(j) c^n ∏ω^f`, `MRightMarked = Σ n ℓ, Mnlr n ℓ r × Fin (ℓ+1)`
  (marked left boundary vertex at distance j from the sink; rooted bipolar maps are rigid), law = normalized sum of Diracs (7.7, L4739-4757) (BODY_MATCH OK).
  `FacesIn`/`weightRepJ` match "type (y+1,-x+1), (x,y) ∈ 𝒥∖{(1,-1)}" with `Step.face x y` = the step `(-x,y)`, i.e. type `(y+1,x+1)`; `weightRepJ` =
  `∏_{(x,y)} ω_{y+1,x+1}^{f_{y+1,x+1}}` (finprod with finite support).
- Provider hygiene: no `sorry/admit/native_decide/axiom/unsafe/opaque/implemented_by/@[extern]/set_option` in `Internal/Lemma35`, `Internal/Sec7Base`,
  `Internal/Examples`, `Internal/Anchors` (grep). Only `Frozen.Anchors` imports in those providers are the dependency's sealed anchors (`BipolarBusemann.Frozen.Anchors.*`
  for the re-exports); `Internal/Sec7Base/*` imports no project `Frozen/Anchors`. The only `*_of_*` helpers in the target providers
  (`strong_baxter_of_q`, `poset_vertices_of_q`, `gammaOf_of_cos`, `hω_of_real`, `weightRepJ_eq_weightRep`) are used with proved arguments in the final terms (axioms clean, so
  no `sorryAx`; q-hypotheses are the uniqueness-conjunct inputs). `prop_4_7` uses the dependency's `lemma45`, proved from `lemma45_of_glue_h1` applied to the proved `h1good_ae` and `h1_of_good`.
- Observation (not a defect): the docstring of `Weights` in the dependency labels the fields as (1.3)/(1.5) in swapped order (paper (1.3) = moment, (1.5) = non-diagonal
  weight). Content is correct; the dependency is sealed and audited.

## Re-exports of [BGW26a]

Binder table common to the 13 `thm_1_6/1_7/1_8` re-exports (each type is structurally identical to the sealed dependency anchor):
| Binder | Source | Bin |
|---|---|---|
| `W : Weights` | standing (1.3)-(1.5) | STANDING |
| `xdp : XDPKind` | "XDP ∈ {LDP, SDP}" | SOURCE |
| `X` / `Y` / `Y1` (+ `hX`, `hY`, `hY1` measurable) | "the Busemann function" (measurable version) | TYPING/CONVENTION (R4/AUTO-13) |
| `hB`, `hBX`, `hBY`, `hBY1` (`BusemannAlong ...`) | "X is the Busemann function" (Def 1.5/4.1) | SOURCE (the identification) |
Counts per anchor: see each entry; EXCESS 0 everywhere.

### prop_1_5 (thm.prop_1_5.v1, paper.txt:L389-403)
SEAL: OK (no diff; SEALED; regions/ABI match; provider `type_of% @BipolarBusemann.thm_1_6`).
DECLARATION_FIDELITY: PASS.
| Item | Source | Lean | Bin |
|---|---|---|---|
| a.s. existence & uniqueness, X(0)=0, (1.12) for any distinct sequence w_j joinable from x_k,x_k' | L380-403 | `∀ᵐ ξ, BusemannExistsAlong xdp univ ... (xk (shiftSeq ξ 0))` (admissible seq. exists, `∃!` U, U(0)=0, limit identity) | EXACT (Def 1.5 via sealed dependency) |
| M_{0,∞} from `Z|[0,∞)`, x_k enumerated with outgoing edge | Def 1.4 | `shiftSeq ξ 0`, `xk`, quiver `HalfPlane ζ` of present edges | EXACT (checked pp.explicit: `instQuiverHalfPlane`) |
| measurable version | not stated (assumed) | second conjunct `∃ X measurable, a.s. BusemannAlong` | SAFE-STRONGER (as dependency) |
Counts: SOURCE 1 (xdp), STANDING 1, TYPING 0, RULED 0 (AUTO-13 by reference), EXCESS 0. EXACT 2, SAFE-STRONGER 1, WEAKER 0, EXCESS 0.
INHABITATION: OK (`Weights` inhabited by sealed `example_triangulation`; conclusion is an existence statement).
AXIOMS: propext, Classical.choice, Quot.sound (export and provider).
PROVIDER: OK (alias of sealed dependency theorem).
STATUS: PROVED

### prop_1_7_i (paper.txt:L434-447)
SEAL: OK. DECLARATION_FIDELITY: PASS. | Source | Lean | Bin | : independent increments `{X(k)-X(k-1)}_{k∈ℤ}` | `iIndepFun (fun k ξ => X ξ k - X ξ (k-1)) W.lawZ` over `k : ℤ` | EXACT |.
Counts: SOURCE 1, STANDING 1, TYPING/CONVENTION 2 (X,hX), SOURCE 1 (hB), EXCESS 0; EXACT 1, others 0.
INHABITATION: OK (hypotheses jointly satisfiable via `prop_1_5` conj. 2, composition probe applies this export). AXIOMS: standard three. PROVIDER: OK (alias of `thm_1_7_i`). STATUS: PROVED

### prop_1_7_ii
SEAL: OK. DECLARATION_FIDELITY: PASS.
| Item | Source | Lean | Bin |
|---|---|---|---|
| k ≥ 1 increments identically distributed | (ii) | `∀ k ≥ 1, IdentDistrib (X k - X (k-1)) (X 1 - X 0)` | EXACT |
| k ≤ 0 increments identically distributed | (ii) | `∀ k ≤ 0, IdentDistrib (X k - X (k-1)) (X 0 - X (-1))` | EXACT |
Counts: EXACT 2, others 0; binders as common. INHABITATION: OK. AXIOMS: standard. PROVIDER: OK. STATUS: PROVED

### prop_1_7_iii
SEAL: OK. DECLARATION_FIDELITY: PASS.
| Item | Source | Lean | Bin |
|---|---|---|---|
| LDP: X(k)-X(k-1) ≤ -1 for k ≥ 1 | (iii) | `xdp = ldp → ... ≤ -1` inside `∀ᵐ ξ, ∀ k ≥ 1` | EXACT |
| SDP: X(k)-X(k-1) ≥ -1 for k ≥ 1 | (iii) | `xdp = sdp → -1 ≤ ...` | EXACT |
Counts: EXACT 2. INHABITATION: OK. AXIOMS: standard. PROVIDER: OK. STATUS: PROVED

### prop_1_7_iv
SEAL: OK. DECLARATION_FIDELITY: PASS: `¬ ∃ c : ℤ, (W.lawZ.map fun ξ => X ξ 1).support = {c}` is "the support of X(1) is not a singleton" (EXACT; `Measure.support` on discrete ℤ; measurability of `X · 1` from `hX`, so `map` is the true pushforward). Counts: EXACT 1.
INHABITATION: OK. AXIOMS: standard. PROVIDER: OK. STATUS: PROVED

### prop_4_2_exists_y (paper.txt:L1615-1620 with Def 4.1)
SEAL: OK. DECLARATION_FIDELITY: PASS.
| Item | Source | Lean | Bin |
|---|---|---|---|
| y_k, k ≥ 0, along β_0^V, y_0 = x_0; Busemann function of M_{0,∞} along {y_k} exists (Def 4.1, K = ℤ≥0) | Prop 4.2 | `BusemannExistsAlong xdp (Set.Ici 0) _ (shiftSeq ξ 0) (fun k => yVtx (shiftSeq ξ 0) k.toNat)` (vertices exist, admissible w, `∃!` U, U(0)=0) | EXACT |
| measurable version | assumed | `∃ Y measurable, a.s. BusemannAlong ...` with `Y ξ k.1.toNat` | SAFE-STRONGER (as dependency) |
Counts: EXACT 1, SAFE-STRONGER 1, EXCESS 0. INHABITATION: OK. AXIOMS: standard. PROVIDER: OK (alias of `prop_1_8_exists_y`). STATUS: PROVED

### prop_4_2_exists_z
Same as exists_y for `{z_k}` along `β_{-1}^V`, z_0 = x_{-1} (`zVtx`). SEAL: OK. DECLARATION_FIDELITY: PASS (EXACT 1, SAFE-STRONGER 1, EXCESS 0). INHABITATION: OK. AXIOMS: standard. PROVIDER: OK. STATUS: PROVED

### prop_4_2_i
SEAL: OK. DECLARATION_FIDELITY: PASS: `iIndepFun (fun (k : ℕ+) ξ => Y ξ k - Y ξ (k-1))` = independence of `{Y(k)-Y(k-1)}_{k≥1}` (EXACT 1). Binders: W STANDING, xdp SOURCE, Y/hY CONVENTION, hB SOURCE; EXCESS 0.
INHABITATION: OK (`prop_4_2_exists_y`). AXIOMS: standard. PROVIDER: OK. STATUS: PROVED

### prop_4_2_ii
SEAL: OK. DECLARATION_FIDELITY: PASS: `∀ k : ℕ+, IdentDistrib (Y k - Y (k-1)) (Y 1 - Y 0)` (EXACT 1). INHABITATION: OK. AXIOMS: standard. PROVIDER: OK. STATUS: PROVED

### prop_4_2_iii
SEAL: OK. DECLARATION_FIDELITY: PASS: a.s., for all `k ≥ 1`, LDP `≤ -1`, SDP `≥ -1` (EXACT 2). INHABITATION: OK. AXIOMS: standard. PROVIDER: OK. STATUS: PROVED

### prop_4_2_iv
SEAL: OK. DECLARATION_FIDELITY: PASS: support of `Y(1)` not a singleton (EXACT 1). INHABITATION: OK. AXIOMS: standard. PROVIDER: OK. STATUS: PROVED

### prop_4_2_law_z
SEAL: OK. DECLARATION_FIDELITY: PASS.
| Item | Source | Lean | Bin |
|---|---|---|---|
| Y_{-1} =ᵈ Y as random elements of ℤ≥0 → ℤ | L1676-1678 | `IdentDistrib Y₁ Y W.lawZ W.lawZ` for measurable versions Y of {y_k}, Y₁ of {z_k} | EXACT (given measurable versions; CONVENTION as above) |
Binders: W STANDING, xdp SOURCE, Y,hY,hBY,Y₁,hY₁,hBY₁ CONVENTION/SOURCE; EXCESS 0. INHABITATION: OK (both versions from the sealed existence anchors; composition probe applies this export to them). AXIOMS: standard. PROVIDER: OK. STATUS: PROVED

### prop_4_2_v
SEAL: OK. DECLARATION_FIDELITY: PASS: `IndepFun (fun ξ (k:ℕ) => Y ξ k) (fun ξ (k:ℕ) => X ξ k)` is the independence of `Y` and `X|[0,∞)` as ℤ≥0-indexed sequences (EXACT 1). Binders: X,hX,hBX and Y,hY,hBY as above. INHABITATION: OK (probe). AXIOMS: standard. PROVIDER: OK. STATUS: PROVED

### prop_4_7 (paper.txt:L1907-1911)
SEAL: OK (zero diff; SEALED; provider `Internal.prop_4_7` from the dependency's `Internal.Section4.lemma45` bullets 1-2).
DECLARATION_FIDELITY: PASS.
| Item | Source | Lean | Bin |
|---|---|---|---|
| ∀ k ∈ ℤ | stated | `(k : ℤ)` | EXACT |
| P_{x_k} leftmost XDP geodesic in M_{0,∞} from x_k to ∞ | stated | `qSideMap true xdp _ (shiftSeq ξ 0) k` (`qGeod left=true`: leftmost, from `xk`) | EXACT |
| left/right submaps (including P_{x_k}) independent | stated | `IndepFun (qSideMap ... true ...) (qSideMap ... false ...) W.lawZ` in `Option LocalMap` | EXACT (see note) |
| a.s. both submaps are defined (`isSome`) | implicit | first conjunct | SAFE-STRONGER (needed for the random objects to exist; as dependency, documented) |
Counts: binders W STANDING, xdp SOURCE, k SOURCE; EXCESS 0. EXACT 3, SAFE-STRONGER 1.
INHABITATION: OK (a.s. definedness is the first conjunct; composition probe applies the export). AXIOMS: standard.
PROVIDER: OK (the conditional helper `lemma45_of_glue_h1` is applied to the proved `h1good_ae`, `h1_of_good`; the axioms of the export contain no `sorryAx`). STATUS: PROVED

## Lemma 3.5

### lemma_3_5 (thm.lemma_3_5.v1, paper.txt:L1526-1553, PDF p. 26)
SEAL: OK (proof body only; `by exact Internal.lemma_3_5 ...`; SEALED; ABI = manifest).
DECLARATION_FIDELITY: PASS.
| Item | Source | Lean | Bin |
|---|---|---|---|
| `𝒥 ⊆ I`, `(1,-1) ∈ 𝒥` | stated | `𝒥 : Set Step`, `Step.east ∈ 𝒥` | SOURCE (Step = I) |
| `ℓ, r, n ≥ 1` | stated | `hn hℓ hr` | SOURCE |
| bijection: walks (start (0,0), end (ℓ-1,-r+1), n-1 steps, in [0,∞)×[-r+1,∞), steps in 𝒥) ↔ maps (n edges, ℓ left, r right, faces `(y+1,-x+1)`, (x,y) ∈ 𝒥∖{(1,-1)}) | stated | `∀ w : ConeWalk, steps ∈ 𝒥 → ∃! c, KReps (runSteps w) c ∧ FacesIn 𝒥 c` and `∀ c, FacesIn 𝒥 c → ∃! w, steps ∈ 𝒥 ∧ KReps (runSteps w) c` | EXACT (well-defined, onto, injective; no-missing-edge maps: `Rep`/`IsMnLR`, footnote 16) |
| conditioning event of positive probability | stated hypothesis | `0 < W.lawZ (coneEvent n ℓ r ∩ {ξ 1..ξ n-1 ∈ 𝒥})` | SOURCE |
| law (3.5): ∃ C^𝒥 > 0, P(M_n = m) = C⁻¹ ∏ ω^f for every admissible m | stated | `∃ C : NNReal, 0 < C ∧ ∀ M, FacesIn 𝒥 [M] → cond W.lawZ (E ∩ J) {KReps (runSteps (walkPrefix ξ (n-1))) [M]} = C⁻¹ * weightRepJ W.ω 𝒥 M` | EXACT (constant scope: C after (𝒥,n,ℓ,r), before M; the event set `E ∩ J` is measurable, so `cond` is the true conditional probability) |
| two conjuncts share no witness | | separate conjuncts | EXACT |
Counts: SOURCE 4 (𝒥, h𝒥, n/ℓ/r, hn/hℓ/hr), STANDING 1 (W), TYPING 0, RULED 0, EXCESS 0. EXACT 4 (rows), WEAKER 0, EXCESS 0.
INHABITATION: OK (sorry-free probe: the positivity hypothesis holds for `𝒥 = {east}`, `n = ℓ = r = 2`; `Weights` inhabited; conclusion is non-trivial since `0 < C`).
AXIOMS: standard three. PROVIDER: OK (`Lemma35.lemma_3_5_proof`: bijection from `Cor26.coneEquiv`, `kreps_iff_coneEquiv`; law from `Cor26.lawZ_cyl_cone`, `inter_coneEvent_eq_cyl`; the helper `weightRepJ_eq_weightRep` proved; no assumed package).
STATUS: PROVED

## Definitions 1.10 and 7.2 (well-definedness and probability)

Definition-semantics lines (as a unit with `leftTiltedLaw`/`uTiltedLaw`): BODY_MATCH OK; PUBLIC_CARRIER OK (discrete σ-algebra on countable `MRight r`, `MRightMarked r`); WELL_DEFINEDNESS: the
anchors below, proved on the real carriers for all `W`, `r ≥ 1`; CHARACTERIZATION N/A_LITERAL (literal formulas (1.22), (7.7) plus the normalization anchors); CHOICE_INDEPENDENCE N/A (no choice).
Binder table (all four): `W : Weights` STANDING; `r` SOURCE; `hr : 1 ≤ r` SOURCE ("r ∈ ℤ≥1"). Counts: SOURCE 2, STANDING 1, EXCESS 0.

### def_1_10_wellDefined (paper.txt:L556-564)
SEAL: OK. DECLARATION_FIDELITY: PASS.
| Item | Source | Lean | Bin |
|---|---|---|---|
| C̃_r > 0 | "C̃_r > 0 is the normalizing constant" (footnote 9: some map has positive weight) | `0 < leftTiltedTotal W r` | EXACT |
| C̃_r < ∞ | "well-defined in the sense that C̃_r is finite; see Lemma 7.1" | `leftTiltedTotal W r < ⊤` | EXACT |
Counts: EXACT 2. INHABITATION: OK (statement for all `W`; the positivity is proved from `P(E) > 0`, no extra hypothesis). AXIOMS: standard. PROVIDER: OK (`C̃_r = ∫⁻_E (L(τ)+1) dP` by the decomposition over cylinders `leftTiltedTotal_eq`, finiteness from the in-project `lemma_7_1_integrable_proof`, positivity from `lawZ_eventR_pos` and `one_le_bdyLen`; no conditional helper).
STATUS: PROVED

### def_1_10_prob
SEAL: OK. DECLARATION_FIDELITY: PASS: `IsProbabilityMeasure (leftTiltedLaw W r)` (EXACT; this is that (1.22) defines a law). INHABITATION: OK. AXIOMS: standard. PROVIDER: OK (from `def_1_10_wellDefined_proof` via `isProbabilityMeasure_tilted`). STATUS: PROVED

### def_7_2_wellDefined (paper.txt:L4752-4764)
SEAL: OK. DECLARATION_FIDELITY: PASS: `0 < uTiltedTotal W r ∧ uTiltedTotal W r < ⊤` (EXACT 2). INHABITATION: OK. AXIOMS: standard.
PROVIDER: OK (`uTiltedTotal_eq`, `uTiltedMass_marginal_le`: `U(ℓ) ≤ ℓ+1` bounded comparison with Def 1.10, as the paper; `one_le_U_nat`, `sum_range_uJump` proved). STATUS: PROVED

### def_7_2_prob
SEAL: OK. DECLARATION_FIDELITY: PASS: `IsProbabilityMeasure (uTiltedLaw W r)` (EXACT 1). INHABITATION: OK. AXIOMS: standard. PROVIDER: OK (from `def_7_2_wellDefined_proof`). STATUS: PROVED

## Section 1.4 examples (ruling R1)

All seven: the statement is `∃ W : Weights, ω = displayed ∧ ν = displayed ∧ ρ = ... ∧ gammaOf W = ...` (only strong Baxter and posets-by-edges carry the `∃!` solution claim), where
`W.nuMass east = c`, `W.nuMass (face x y) = c ω_{y+1,x+1}` (the step `(-x,y)`), `W.rho` is the true correlation `Cov(L,R)/(σ_L σ_R)` of (1.9) (`covariance` of the step coordinates under `W.nu`, divided by the dependency's `sigmaL * sigmaR`),
and `gammaOf W = sqrt((4/π) arccos(-ρ))` (inverts (1.10) on γ² ∈ (0,2), checked). Binder bins: `k`, `hk` SOURCE (kangulation only); `q` and its three conditions SOURCE (strong Baxter / posets by edges, "unique solution in (0,1)"); the existential `W : Weights`
carries (1.3)-(1.5) (STANDING), so the statements also certify that the displayed weights satisfy (1.3)-(1.5) with some η > 0 (the R1 requirement). The [BGSP26] exponents/numerics are not stated (R1/R2 exclusion): consistent. EXCESS 0 in all seven.
I recomputed each family by hand against the PDF: `c = (1+Σω)⁻¹` and `ν(-x,y) = c ω_{y+1,x+1}` give the stated values; ρ and γ follow from (1.10).

### example_triangulation (paper.txt:L664-690)
SEAL: OK. DECLARATION_FIDELITY: PASS.
| Item | Source | Lean | Bin |
|---|---|---|---|
| ω_{1,2}=ω_{2,1}=1, others 0 | stated | `W.ω a b = if (a=1∧b=2)∨(a=2∧b=1) then 1 else 0` | EXACT |
| ν(1,-1)=ν(-1,0)=ν(0,1)=1/3 | stated | `nuMass east = 1/3`, `face 1 0`, `face 0 1` | EXACT |
| other steps mass 0 | implicit (ν supported on these) | `∀ (x,y) ≠ (1,0),(0,1), nuMass (face x y) = 0` | EXACT |
| ρ = -1/2, γ = √(4/3) | stated | `W.rho = -1/2`, `gammaOf W = √(4/3)` | EXACT |
Counts: EXACT 4. INHABITATION: OK (it is itself the `Weights` inhabitation witness). AXIOMS: standard. PROVIDER: OK (`Examples.example_triangulation_proof`; no conditional helper). STATUS: PROVED

### example_baxter (L691-712)
SEAL: OK. DECLARATION_FIDELITY: PASS: `ω a b = (1/2)^(a+b)`; `nuMass east = 1/2` (c = 1/(1+1)); `nuMass (face x y) = (1/2)^(x+y+3)` (= `2^{-x-y-3}`); `ρ = -1/2`; `γ = √(4/3)` (EXACT 4). INHABITATION: OK. AXIOMS: standard. PROVIDER: OK. STATUS: PROVED

### example_kangulation (L713-728)
SEAL: OK. DECLARATION_FIDELITY: PASS: for `k ≥ 3`, `ω a b = 2/((k-1)(k-2)) 1_{a+b=k}` (ℕ-subtractions are safe since `k ≥ 3`), `nuMass east = (k-2)/k` (Σω = 2/(k-2)), `nuMass (face x y) = 2/(k(k-1)) 1_{x+y=k-2}` (type (y+1,x+1) has degree x+y+2 = k), `ρ = -1/2`, `γ = √(4/3)` (EXACT 4; the `∃ W` also certifies (1.3)-(1.5) for every `k ≥ 3`). INHABITATION: OK (k ≥ 3 nonempty; for k = 3 the weights are the triangulation weights). AXIOMS: standard. PROVIDER: OK. STATUS: PROVED

### example_schnyder (L729-748, (1.24))
SEAL: OK. DECLARATION_FIDELITY: PASS: `ω a b = 2^{-a} 1_{b=2}`; `nuMass east = 1/2`; `nuMass (face x y) = 2^{-(y+2)} 1_{x=1}` (type (y+1, x+1=2); ν(-1,y) = ½·2^{-(y+1)}); `ρ = -1/√2`, `γ = 1` (since arccos(1/√2) = π/4) (EXACT 4). INHABITATION: OK. AXIOMS: standard. PROVIDER: OK. STATUS: PROVED

### example_strong_baxter (L749-777)
SEAL: OK. DECLARATION_FIDELITY: PASS: first conjunct `∃! q, 0<q<1 ∧ q³ = (1-q)²`; second conjunct for any such q: `ω a b = q^{a+b} 1_{a=1 ∨ b=1}`, `nuMass east = (1-q)/(1-q+q²+q³)` (= c, recomputed from Σω = 2q²/(1-q) - q²), `nuMass (face x y) = c q^{x+y+2} 1_{x=0 ∨ y=0}` (covers ν(0,0)=cq², ν(-x,0)=cq^{x+2}, ν(0,y)=cq^{y+2}), `ρ = -(1-q)/2`, `γ = √((4/π) arccos((1-q)/2))`. Cross-check with the paper's numerics: q ≈ 0.570 gives ρ ≈ -0.215 and γ ≈ 1.313, as printed (the "1/2" exponent in the garbled text belongs to γ, not ρ; the PDF value ρ ≈ -0.215 confirms ρ = -(1-q)/2). EXACT 5 (uniqueness, ω, c, ν, ρ/γ).
INHABITATION: OK (the `∃!` conjunct gives a q). AXIOMS: standard. PROVIDER: OK (`strong_baxter_of_q` is applied to the q of the statement under exactly the source hypotheses). STATUS: PROVED

### example_poset_edges (L795-815)
SEAL: OK. DECLARATION_FIDELITY: PASS: `∃! q_e, q⁴ = (1-q)³`; for it `ω a b = q^{a+b} 1_{a≥2 ∧ b≥2}`, `nuMass east = 1/(2-q)`, `nuMass (face x y) = q^{x+y+2}/(2-q) 1_{x,y≥1}` (face type (y+1,x+1) with both ≥ 2), `ρ = -(2-q)/2`, `γ = √((4/π) arccos((2-q)/2))`. Numerics: q_e ≈ 0.55, ρ ≈ -0.725, γ ≈ 0.983 as printed. EXACT 5. INHABITATION: OK. AXIOMS: standard. PROVIDER: OK (helper-free). STATUS: PROVED

### example_poset_vertices (L816-877)
SEAL: OK. DECLARATION_FIDELITY: PASS: `q_v = (3-√5)/2` (satisfies q = (1-q)²), `ω a b = q^{a+b-2}/(1-q) 1_{a,b≥2}`, `nuMass east = 1-q`, `nuMass (face x y) = q^{x+y} 1_{x,y≥1}`, `ρ = -(2-q)/2 = -(1+√5)/4 = -cos(π/5)` (three equal forms stated), `γ = 2/√5` (γ² = (4/π)(π/5) = 4/5). Verified: Σω = q²/(1-q)³ and 1+Σω = 1/(1-q) iff q = (1-q)². EXACT 6. INHABITATION: OK. AXIOMS: standard. PROVIDER: OK (`poset_vertices_of_q` applied to the explicit q_v). STATUS: PROVED

## Findings

No FAIL. No EXCESS or WEAKER rows. No unregistered deviation.
1. (Info) The 14 re-exports are strengthened by "a measurable version exists" (prop_1_5, exists_y, exists_z) and "a.s. the two submaps are defined" (prop_4_7); both are the dependency's documented strengthenings, covered by AUTO-13/R4.
2. (Info) `prop_4_7` is a re-export of an internal lemma of the dependency (`Internal.Section4.lemma45`), not of a sealed anchor; its type and axioms are clean and the helper `lemma45_of_glue_h1` is discharged, but the statement is only audited here (in this project), and in the dependency by its Section 4 modules (not re-audited).
3. (Info) `cond` in Lemma 3.5(2) is applied to a measurable conditioning set; the conditioned set `{KReps ...}` needs no measurability (`cond_apply`).
4. (Info) Dependency docstring swaps the (1.3)/(1.5) labels on `Weights` fields; harmless.
