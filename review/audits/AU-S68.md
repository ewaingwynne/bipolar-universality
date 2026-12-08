# Audit AU-S68 (post-seal)

Auditor: fresh Sonnet. Targets: prop_2_3, thm_1_9_vb, thm_1_9_vb_centered, thm_1_6_sdp, lemma_7_1_integrable, lemma_8_1,
lemma_8_2, prop_1_14. Project head at audit time: 805239b.

## Common checks (all 8 anchors)

- `git diff 8a87e41 -- Frozen/Anchors/<name>.lean`: the only change in each file is `by sorry` -> `by exact BipolarUniversality.Internal.<name> ...`
  (proof body only). Manifest state of every one: `SEALED` (102/102 anchors SEALED); `draft_allowlist` empty.
- `python3 -I tools/leanprobe.py verify-abi frozen-anchor-manifest.json`: `ABI OK (102 anchors)`.
  `python3 -I tools/check_frozen_anchors.py --root . --manifest frozen-anchor-manifest.json`: `FROZEN-ANCHOR GUARD OK`.
- `python3 -I tools/quiver_scan.py`: `150 carrier/instance occurrences; suspicious: 0`, `QUIVER SCAN OK`.
- `#print axioms` via `leanprobe.py axioms BipolarUniversality.Frozen.Anchors.<n> BipolarUniversality.<n>`: for all 8,
  `["propext","Classical.choice","Quot.sound"]`, nonstandard `[]`.
- Source: `paper.txt` L406-424, L473-523, L1050-1129, L4646-4674, L5034-5200, L905-945, L180-262; formulas (1.13), (1.18)-(1.21),
  (1.25), (1.26), (2.4)-(2.7) checked against the PDF pages 8, 9, 15, 19 (rendered).
- Weights binder expansion (BipolarBusemann `Weights`): `ω`, `η` (STANDING), `η_pos` (STANDING: (1.3) `η > 0`; the paper's `η in (0,1)` is
  equivalent since `a^{2+η} >= a^{2+η'}` for `a >= 1`, `η' < η`), `nonDiag` ((1.5)), `sum_left`/`sum_right` ((1.4)), `moment` ((1.3)): all STANDING.
  `DiagWeights` (§1.5): `ω`, `η`, `η_pos`, `diag` (the §1.5 diagonality), `sum_left`, `sum_right` ((1.4)), `moment` ((1.3)); (1.5) is correctly omitted: all STANDING.
- Non-vacuity probe (compiled, deleted): `example_triangulation` gives a `Weights`; `prop_1_5 W sdp` gives a measurable `X` with `hB`;
  `prop_4_2_exists_y W sdp` gives a measurable `Y` with `hBY` (so hypotheses of prop_2_3, thm_1_9_vb, thm_1_9_vb_centered,
  thm_1_6_sdp are jointly inhabited for a real `W`); an explicit `DiagWeights` (`ω_{2,2} = 1`, others `0`, `η = 1`) was constructed (all four sums proved);
  `BipolarBusemann.lemma_2_18` gives `0 < W.lawZ (eventR r)`.
- Elaboration probe (compiled, deleted): independent re-statements of lemma_8_1 and lemma_8_2 with explicit `@Quiver.Path (Vtx ξ) (instQuiverVtx ξ)`,
  `@XDPKind.dist _ (StageVtx _) (instQuiverStageVtx _)` closed by `lemma_8_1 D` / `lemma_8_2 D`; `pp.explicit` print of `lemma_8_1` and `diamL`
  show the intended instances (`instQuiverVtx ξ`, `instQuiverStageVtx s`).
- Import hygiene: no DRAFT_SORRY anchor exists; providers import `Frozen/Anchors` only for sealed anchors they consume
  (Prop114.Main -> lemma_8_2; Thm16.SdpFinal -> thm_1_9_vb, thm_1_9_vb_centered; Sec6 -> prop_1_7_*, prop_4_2_*, prop_4_3_sdp, cor_4_8, as in the paper's proofs).
  No `sorry/axiom/native_decide/maxHeartbeats/unsafe/opaque/implemented_by/@[extern]` under `Internal/` or `Infrastructure/`.
  Conditional helpers (`prop_2_3_of_zero_means`, `rel61_of_weights`) are discharged in `Sec6/Prop23Proof.lean` (zero means from Lemma 6.3); the sorry-free
  axiom closure of the final terms confirms every conditional helper is discharged. Proof-internal `Prop` packages (`Rel61`, `HG`, `Bnd`, `DiagStep`)
  are not in any source-facing type.

## prop_2_3 (Proposition 2.3, paper.txt L1120-1129, PDF p. 19)

SEAL: OK (proof body only; SEALED; ABI OK).

DECLARATION_FIDELITY: PASS. Conclusion: `∃ cs > 0` shared by (2.6) `Ψ(y) - (1 + cs y^{dS/2}) = o(y^{dS/2})` and (2.7)
`Φ(y) - (1 + (σR/σL) cs y^{dS/2}) = o(y^{dS/2})` as `y ↓ 0` (`𝓝[>] 0`), `dS = dS (gammaOf W)`, `Ψ(y) = G(iy) = E[exp(i·(iy)·(X1-X0))] = E[e^{-y X(1)}]` (SDP sign
convention (2.4)), `Φ` likewise with `Y`. `gammaOf W = sqrt((4/π) arccos(-ρ))` inverts (1.10).

| Binder | Bin | Citation |
|---|---|---|
| `W : Weights` (fields ω, η, η_pos, nonDiag, sum_left, sum_right, moment) | STANDING | (1.3)-(1.5) |
| `X`, `hX : Measurable X` | TYPING | X is a random variable (version of 𝒳) |
| `hBX : ∀ᵐ ξ, BusemannAlong sdp univ ... (xk ..) (X ξ)` | SOURCE | "𝒳 the Busemann function of Prop 1.5" along `{x_k}` (exists: `prop_1_5`) |
| `Y`, `hY : Measurable Y` | TYPING | Y a random variable |
| `hBY : ∀ᵐ ξ, BusemannAlong sdp (Ici 0) ... (yVtx ..) (Y ξ ·.toNat)` | SOURCE | "Busemann function 𝒴 along the leftmost path from x_0" (L1085-1092; exists: `prop_4_2_exists_y`) |

Counts: SOURCE 3 (W-bundle counted STANDING), STANDING 1 bundle (7 fields), TYPING 4, RULED 0, EXCESS 0. Conclusion bins: EXACT (formulas), CONVENTION (the measurable-version reading, R4 P1/P2; `Y` index shifted by `toNat`).

INHABITATION: PASS (probe above: `W`, `X`, `Y` exist simultaneously).
AXIOMS: PASS.
PROVIDER: PASS (`Sec6/Prop23Proof`; functional equation `prop_4_3_sdp`, zero means Lemma 6.3 proved in `ZeroMean*.lean`; helper discharged).
STATUS: PROVED

## thm_1_9_vb (Theorem 1.9 (vb), paper.txt L473-513, PDF p. 9)

SEAL: OK. DECLARATION_FIDELITY: PASS. Conclusion: `∃ cS > 0`, (1.18) `P(X1-X0 > k) = cS k^{-dS/2} + o(·)`; (1.19) coefficient `cS · (-ρ σL σR / ν(1,-1))`;
(1.20) `P(X0-X(-1) < -k)` coefficient `cS · σL σR /(2 ν(1,-1))` as `k → ∞` (real `k`, `atTop`). `ν(1,-1)` is `(W.nuMass Step.east).toReal` (= `c`, `Step.east = (1,-1)`).
Matches (1.21) verified against the PDF; AUTO-7 split (centered statement separate anchor, no shared witness).

| Binder | Bin | Citation |
|---|---|---|
| `W : Weights` | STANDING | (1.3)-(1.5) |
| `X`, `hX` | TYPING | version of 𝒳 |
| `hB` (Busemann property along `x_k`, SDP) | SOURCE | Prop 1.5 / Thm 1.9 "X the Busemann function" |

Counts: SOURCE 1, STANDING 1 bundle, TYPING 2, RULED 0 (AUTO-7 covers the split), EXCESS 0.
INHABITATION: PASS. AXIOMS: PASS. PROVIDER: PASS (`Sec6/VbTail`: Lemma 6.11 Tauberian, `prop_2_3`, `cor_4_8`, `prop_4_5`, Lemma 6.3).
STATUS: PROVED

## thm_1_9_vb_centered (last sentence of Theorem 1.9 (vb), paper.txt L509-513)

SEAL: OK. DECLARATION_FIDELITY: PASS. Conclusion: both increments `X0-X(-1)`, `X1-X0` integrable and `∫ = 0`. Integrability is added to the conclusion
(SAFE-STRONGER; needed since a non-integrable Bochner integral is the junk value `0`, stated in the docstring).

| Binder | Bin | Citation |
|---|---|---|
| `W` | STANDING | (1.3)-(1.5) |
| `X`, `hX` | TYPING | |
| `hB` | SOURCE | as above |

Counts: SOURCE 1, STANDING 1, TYPING 2, EXCESS 0.
INHABITATION: PASS. AXIOMS: PASS. PROVIDER: PASS (`Sec6/VbCentered`).
STATUS: PROVED

## thm_1_6_sdp (Theorem 1.6 SDP bullet, paper.txt L406-424, L516-523, PDF p. 8)

SEAL: OK. DECLARATION_FIDELITY: PASS (CONVENTION bins covered by R4 P1). Conclusion: `∃ cR cL μR μL`, `μR` spectrally positive `dS/2`-stable
(`1 < α`, strictly stable, skewness 1), `μL` strictly stable with skewness `-skS (gammaOf W)` (`skS γ = -(1+2ρ(γ))/(1-2ρ(γ))`, matches (1.13)), and
`TendstoInDistribution` of `ξ ↦ busemannScalingPath (dS γ) (X ξ) k = (t ↦ k^{-2/dS} X(⌊kt⌋))` (real `k → ∞`) in `WholeLineCadlag` (local J1) to
`wholeLineGlueZero` under `μR.prod μL`.
Checked details: `stableExponent α c β = c|u|^α(1 - iβ tan(πα/2) sgn u)` is the Samorodnitsky-Taqqu form with `β = (C⁺-C⁻)/(C⁺+C⁻)` (footnote 8); `α = dS/2 in (1, 3/2)`
so `α ≠ 1`, `tan` finite; `LevyPartitionLaw` fixes all fdd's over partitions of `[0,∞)` (stationary independent increments, exponent `Ψ`, no drift) and the law lives on
càdlàg paths started at 0, so it is the law of the stated Lévy process; `wholeLineGlue` uses the left-limit reversal `y(s-) = X(-s)`, i.e. `Δy(s) = -ΔX(-s)`, which
gives the reversed walk increments `X(-j)-X(-j+1)`; with `c⁺_S, c⁻_S` of (1.21) this yields skewness `-skS` exactly as the paper's proof computes `sk = (c⁺-c⁻)/(c⁺+c⁻)`. Product measure = independence.
Scales `cR, cL` existential (R4 P1); the junk `max k 1` in `busemannScalingPath` affects only `k < 1`.

| Binder | Bin | Citation |
|---|---|---|
| `W` | STANDING | (1.3)-(1.5) |
| `X`, `hX` | TYPING | |
| `hB` | SOURCE | Prop 1.5 Busemann function (SDP) |

Counts: SOURCE 1, STANDING 1, TYPING 2, RULED (R4 P1 conventions in the conclusion), EXCESS 0. Note: `IsStrictStableLaw` also asserts `-1 ≤ β ≤ 1`, which is
true for `β = -skS in (-1,1)` and is not an extra premise (conclusion side).
INHABITATION: PASS. AXIOMS: PASS.
PROVIDER: PASS (`Thm16/SdpFinal` consumes sealed `thm_1_9_vb`, `thm_1_9_vb_centered` and `Infrastructure/StableFCLT`, exactly the paper's proof L516-523; conclusion terms, not premises, so no conditional package).
STATUS: PROVED

## lemma_7_1_integrable (Lemma 7.1, (7.4), paper.txt L4646-4674, PDF p. 73)

SEAL: OK. DECLARATION_FIDELITY: PASS. `∫⁻ ξ, ((L(τ)+1).toNat : ℝ≥0∞) ∂(cond W.lawZ (eventR r)) < ⊤` with frozen `tauR r` (smallest `n >= 1`, `R(n) = -r`) and `eventR r`
(`L(n) >= 0` on `[0,τ]`, `τ=⊤` read as all `n`). `.toNat` is exact on `E` (L(τ) >= 0) and `τ < ∞` a.s. (a null set is irrelevant to the integral).
Claim (7.3) is the sealed `BipolarBusemann.lemma_2_18` (as the paper says), not restated: CONVENTION, noted in the docstring.
Non-vacuity of the conditioning: `0 < W.lawZ (eventR r)` from the sealed `lemma_2_18` (checked by probe), so `cond` is a genuine probability measure. The integrand is measurable (countable-valued
function of the walk and the stopping time `tauR`, whose level sets are cylinder events), so the lintegral is the true expectation.

| Binder | Bin | Citation |
|---|---|---|
| `W : Weights` | STANDING | (1.3)-(1.5) |
| `r : ℕ`, `hr : 1 ≤ r` | SOURCE | "Fix any r ∈ ℤ≥1" |

Counts: SOURCE 1, STANDING 1, TYPING 1 (`r : ℕ`), EXCESS 0.
INHABITATION: PASS. AXIOMS: PASS.
PROVIDER: PASS (`Sec7Base/Lemma71`: optional stopping + Fatou using the ladder-height mean of the skip-free walk; `SkipFreeStepLaw` instance for `W.nu.map negR` proved in the dependency; `lintegral_F_restrict_lt_top`, `lemma_7_1_integrable_proof`; no extra hypotheses).
STATUS: PROVED

## lemma_8_1 (Lemma 8.1, paper.txt L5034-5037, PDF p. 78)

SEAL: OK. DECLARATION_FIDELITY: PASS. `∀ᵐ ξ ∂D.lawZ, ∀ x y : Vtx ξ, ∀ p q : Quiver.Path x y, p.length = q.length` where `Vtx ξ` / `instQuiverVtx ξ` is the frozen whole-plane
map `M_{-∞,∞}` (edges = times `j ∈ ℤ`). `D.lawZ` is `ν⁰` of (1.25): `nuMass east = c`, `nuMass (face x y) = c ω⁰_{y+1,x+1}` (nonzero only for `x = y = h`), `c = (1+Σω⁰)⁻¹`. EXACT.

| Binder | Bin | Citation |
|---|---|---|
| `D : DiagWeights` | STANDING (+ RULED R4 P2 modeling) | §1.5 (L890-905): (1.3), (1.4), diagonal |

Counts: SOURCE 0, STANDING 1 bundle, RULED 1 (R4 P2 `DiagWeights`), EXCESS 0.
INHABITATION: PASS (explicit `DiagWeights`). AXIOMS: PASS. PROVIDER: PASS (`Sec8/Lemma81`, heights on diagonal KMSW maps: every edge raises the height by one; elaboration probe confirms instances).
STATUS: PROVED

## lemma_8_2 (Lemma 8.2, paper.txt L5058-5066, PDF p. 79)

SEAL: OK. DECLARATION_FIDELITY: PASS. `∀ᵐ ξ, ∀ n, diamL (stage ξ 0 n) = ((1 + drawupMax ξ n).toNat) ∧ diamS (stage ξ 0 n) = ((1 + drawupMax ξ n).toNat)`,
`drawupMax = max_{t ≤ n} (L⁰(t) - min_{u ≤ t} L⁰(u))` over `Zwalk .1`; `diamL = ⨆ LDP` over all vertex pairs of the present-edge quiver (value `⊥` when no path, harmless), `diamS = ⨆` over finite SDP.
`stage ξ 0 n` uses increments `ξ 1..ξ n`, i.e. `Z⁰|[0,n]`. `1 + D_n ≥ 1` so `.toNat` exact. E-1 concerns only the proof. EXACT.
Binder: `D : DiagWeights` STANDING (as above); counts as lemma_8_1; EXCESS 0.
INHABITATION: PASS. AXIOMS: PASS. PROVIDER: PASS (`Sec8/Lemma82`, `Stage82`; uses own Lemma 8.1 machinery, no conditional package).
STATUS: PROVED

## prop_1_14 (Proposition 1.14, paper.txt L911-942, PDF p. 15)

SEAL: OK. DECLARATION_FIDELITY: PASS. Two `TendstoInDistribution` conclusions (for `diamL` via `unbotD 0` and for `diamS`; equal by Lemma 8.2, anchor states both) of `diam/√n` to
`σL⁰ · maxDrawup` under `wienerMeasure`, `maxDrawup f = sup_{t∈[0,1]} (f t - inf_{s∈[0,t]} f s)` (the corrected form of E-2; matches the PDF (1.26)).
`σL⁰ = √Var(L⁰(1))` from `ν⁰`. `wienerMeasure` (dependency, sealed project) is the pushforward of the product Gaussian construction; its coordinate process is `IsBrownianReal` with `ω 0 = 0` a.s.
(`exists_wiener` is proved for exactly this measure), and a law on `ContPath` is determined by fdd's, so it is standard Wiener measure. EXACT / CONVENTION (R4 P2 form).
Binder: `D : DiagWeights` STANDING (§1.5); EXCESS 0. `σL⁰ > 0` is implied (`sum_left` forces some `ω⁰_{h,h} ≠ 0`, `h ≥ 2`).
INHABITATION: PASS. AXIOMS: PASS. PROVIDER: PASS (`Prop114/Main`: sealed lemma_8_2, Donsker for `L⁰`, continuity of the maximal drawup, Slutsky).
STATUS: PROVED

## Findings

No FAIL, no EXCESS, no WEAKER item. Observations (no action needed):
1. lemma_7_1_integrable states only (7.4); (7.3) is the sealed `BipolarBusemann.lemma_2_18` as in the paper's own proof (documented in the anchor docstring).
2. thm_1_9_vb_centered adds integrability to the conclusion (SAFE-STRONGER, documented).
3. `DiagWeights` docstring says "satisfying (1.3) and (1.4)", which matches the numbering of the transcript (moment condition (1.3), centering (1.4)); the structure carries both, plus diagonality. Fine.
4. `Weights.η_pos : 0 < η` versus the paper's `η ∈ (0,1)`: equivalent, as noted above.
5. `busemannScalingPath` returns the path for `max k 1` when `k < 1`; irrelevant for the `atTop` limit.
