# AU-S45 post-seal audit (fresh Sonnet auditor)

Targets: prop_4_3_ldp prop_4_3_sdp prop_4_5 prop_4_6 cor_4_8 prop_2_1 prop_5_7_extension prop_5_7_gradient thm_1_9_va thm_1_6_ldp.

## Common checks (all ten anchors)

- `python3 -I tools/check_frozen_anchors.py --root . --manifest frozen-anchor-manifest.json`: `FROZEN-ANCHOR GUARD OK`.
- `git diff 8a87e41 -- <anchor>.lean`: for the eight anchors sealed after the freeze the diff is exactly one line, `by sorry` replaced by
  `by exact BipolarUniversality.Internal.<name> ...` (the proof body between `FROZEN_ANCHOR_PROOF_BEGIN` and `_END`). `prop_5_7_extension` and
  `prop_5_7_gradient` have empty diffs (sealed at the freeze, AUTO-13/AUTO-2).
- Manifest state: all ten `SEALED`.
- ABI: `python3 -I tools/leanprobe.py abi MODULE EXPORT` equals the manifest `abi_sha256` for all ten
  (cor_4_8 7c7577ed.., prop_2_1 60a07e81.., prop_4_3_ldp 1ded04e0.., prop_4_3_sdp 8d67bd4e.., prop_4_5 b99ff308.., prop_4_6 85d12c7b..,
  prop_5_7_extension 3e8ca7c9.., prop_5_7_gradient 062344da.., thm_1_6_ldp 659e05d8.., thm_1_9_va c944beb5..).
- Axioms: `python3 -I tools/leanprobe.py axioms BipolarUniversality.Frozen.Anchors.<n> BipolarUniversality.<n>` gives exactly
  `[propext, Classical.choice, Quot.sound]` for all ten, `nonstandard: []`.
- `python3 -I tools/quiver_scan.py`: `150 carrier/instance occurrences; suspicious: 0`, `QUIVER SCAN OK`.
- `#check` with `pp.explicit true` for `prop_5_7_gradient`: `HarmonicOnNhd` and `gradient` are over `𝕜 = ℝ` with the real inner product on `ℂ`
  (`instInnerProductSpaceRealComplex`), so `‖gradient S (I*y)‖` is the Euclidean gradient norm; `S ↑t` uses the real-to-complex coercion.
- Composition probe (transient, deleted): with the weights of the sealed `example_triangulation`, `prop_1_5`, `prop_4_2_exists_y`,
  `prop_4_2_exists_z` produce `X, Y, Y₁` with all `hX, hBX, hY, hBY, hY₁, hBZ`, and `prop_4_3_ldp`, `prop_4_3_sdp` (sdp versions of X, Y),
  `prop_4_5` (k=i=1, j=0), `prop_4_6`, `cor_4_8` (k=i=1, j=0, `ν(face 1 0) = 1/3 > 0`), `prop_2_1`, `thm_1_9_va`, `thm_1_6_ldp` all typecheck
  when applied to them by name. The file compiled with no errors (only unused-variable linter warnings in the probe).
- Provider closure: 178 project modules (25,585 lines outside `Frozen/`) in the union import closure of the ten providers. No `sorry`, `admit`,
  `native_decide`, `implemented_by`, `@[extern]`, `maxHeartbeats`, or line-initial `axiom`/`unsafe`/`opaque` in `Internal/` or `Infrastructure/`.
  Frozen anchors imported in the closure are only sealed ones used as intended (`prop_1_7_*`, `prop_4_2_*`, `prop_4_3_ldp`, `prop_4_5`,
  `cor_4_8`, `prop_2_1`, `thm_1_9_va`).

## Reconstruction of the sources (read from PDF pp. 8, 9, 18, 28, 29, 31-32, 37-38, 48 and `paper.txt`)

- Prop 4.3 (PDF p. 28-29): (4.5) `Σ ν(i,j) conj(G)(t)^j H(t)^{-i} = 1` (bar on G, LDP); (4.6) `Σ ν(i,j) G(t)^j conj(H)(t)^{-i} = 1` (bar on H, SDP).
  `G, H` are the characteristic functions `E[e^{-it·}]` (LDP) / `E[e^{it·}]` (SDP) of `X(1)-X(0)`, `Y(1)-Y(0)`. `I = {(1,-1)} ∪ {(-x,y)}`.
  Lean matches the bars, exponents, signs and index set (`Step.vec`).
- Prop 4.5: `P(E^k_ij) = ν(-i,j)/ν(1,-1)`, `i ≥ k ≥ 1`, `j ≥ 0`, `τ = inf{n ≥ 1 : L(n) < 0}`.
- Prop 4.6: under `E^k_ij` with `ν(-i,j) > 0`, `Y(0)-Y(i+1-k)`, `Y(i+1-k)-X(-1)`, `Y_{-1}(0)-Y_{-1}(1)` are jointly independent with laws
  `Y'(0)-Y'(i+1-k)`, `X'(j+1)-X'(0)`, `Y''(0)-Y''(1)`.
- Cor 4.8: given all `E^k_ij` and `(A,B)`, `X(0)-X(-1) =d -Y'(A) + X'(B)`.
- Prop 2.1: `Ψ(y) = 1 - c_ℓ y^{dL/2}(1+o(1))`, `Φ(y) = 1 - (σR/σL) c_ℓ y^{dL/2}(1+o(1))`, `∃ c_ℓ > 0`, shared.
- Prop 5.7 (i)-(iv) and conclusions (extension; (5.26)).
- Thm 1.9(va): (1.14)-(1.17) with `c_L^+ = c_L σLσR/(2ν(1,-1))`, `c_L^- = -ρ c_L σLσR/ν(1,-1)`.
- Thm 1.6 LDP: `{k^{-2/dL} X(⌊kt⌋)}` converges locally-J1 to `X`, `-X|[0,∞)` a `dL/2`-stable subordinator, `X(-·)|[0,∞)` a `dL/2`-stable Lévy process
  of skewness `-sk_L`, independent; `sk_L = (1+2ρ)/(1-2ρ)`, `dL = 2 - γ²/2`. Sanity of skewness sign: increments of `s ↦ X(-s)` have upward tail `c_L^-`
  and downward tail `c_L^+`, so `(c^- - c^+)/(c^- + c^+) = -sk_L`, as stated.

## Per anchor

Binder legend: S = SOURCE/STANDING, T = TYPING, R = RULED (frozen-surface convention approved in R4/P3), E = EXCESS. Standing "Busemann" hypotheses
`hBX`, `hBY`, `hBZ` say that the chosen measurable version is the Busemann function of Prop 1.5 / Prop 4.2 / Def 4.1 (existence is the sealed
re-exports `prop_1_5`, `prop_4_2_exists_y/z`).

### prop_4_3_ldp
- SEAL: OK (one-line proof-body diff, SEALED, ABI match).
- DECLARATION_FIDELITY: PASS

| binder | bin | citation |
|---|---|---|
| W : Weights | T (S: standing assumptions (1.3)-(1.5) via `Weights`) | paper.txt:L185-229 |
| X, hX (measurable) | T / R | R4 P3: statement quantifies over measurable versions of 𝒳 |
| hBX (X Busemann along x_k, LDP) | S | Prop 1.5, paper.txt:L356-371 |
| Y, hY | T / R | as above |
| hBY (Y Busemann along y_k, LDP) | S | Prop 4.2 / Def 4.1 |

  Counts: S 2, T 3 (W, X, Y), R 2 (hX, hY), E 0. Conclusion: `∃ r>0, ∀ t∈(-r,r)`, plus `G≠0`, `H≠0`, summability, then the sum equals 1 (SAFE-STRONGER:
  the extra conjuncts make the paper's negative powers and convergent sum meaningful; they are conclusions, not hypotheses). Constants: `r` before `t`. Fidelity bins:
  conclusion EXACT (up to the added conjuncts, SAFE-STRONGER), bars on `G` (LDP) EXACT, index set EXACT, `WEAKER`: none, `EXCESS`: none.
- INHABITATION: OK (probe above, triangulation weights; `X, Y` from `prop_1_5`, `prop_4_2_exists_y`).
- AXIOMS: OK. PROVIDER: OK (`FuncEq/Prop43.lean` from `prop_4_3_ldp_proof`, closed term; the `FirstStep*`/`Entry*` chain has no unproduced hypotheses; axioms clean).
- STATUS: PROVED

### prop_4_3_sdp
Same as prop_4_3_ldp with `XDPKind.sdp`; bar on `H` (4.6) and `G^j conj(H)^{-i}` EXACT. Binders: S 2, T 3, R 2, E 0.
- SEAL OK, DECLARATION_FIDELITY PASS, INHABITATION OK (sdp probe), AXIOMS OK, PROVIDER OK.
- STATUS: PROVED

### prop_4_5
- SEAL: OK. DECLARATION_FIDELITY: PASS. Binders: W (T), k i j (T), hk : 1 ≤ k (S), hki : k ≤ i (S). S 2, T 2, R 0, E 0.
  `W.lawZ (EEvent k i j) = nuMass(face i j)/nuMass east` in `ℝ≥0∞` (EXACT; `ν(1,-1) = c ∈ (0,∞)` so the division is the real quotient). `EEvent`:
  `∃ n, tauNeg = n ∧ L(n) = -k ∧ Z(n)-Z(n-1) = (-i,j)`, `tauNeg` = `inf{n ≥ 1 : L(n) < 0}` (EXACT; `ξ 1, ξ 2, ...` are the walk increments, `shiftSeq ξ 0 i = ξ (i+1)`).
  `j ≥ 0` is `j : ℕ`.
- INHABITATION: OK (triangulation, k=i=1, j=0 gives `ν(face 1 0)/ν(east) = 1`... for the triangulation both masses are 1/3; in general `ν/c` can be < 1 and > 0; the event is not forced empty or full by the statement). AXIOMS OK. PROVIDER OK.
- STATUS: PROVED

### prop_4_6
- SEAL OK. DECLARATION_FIDELITY: PASS.

| binder | bin | citation |
|---|---|---|
| W, xdp, X, Y, Y₁ | T | quantification over XDP ∈ {LDP,SDP}, versions |
| hX, hY, hY₁ | R | R4 P3 |
| hBX, hBY, hBZ | S | Prop 1.5, 4.2 (Y along y_k, Y_{-1} along z_k) |
| k i j, hk : 1 ≤ k, hki : k ≤ i | T, S, S | (4.8) |
| hν : 0 < ν(face i j) | S | "Suppose ν(-i,j) > 0" |

  Counts: S 6, T 5 (W xdp X Y Y₁) + 3 (k i j), R 3, E 0. Conclusion: `iIndepFun ![..] (cond lawZ E)` for the three increments (EXACT, `Y(0)-Y(i+1-k)`, `Y(i+1-k)-X(-1)`, `Y₁(0)-Y₁(1)`), and
  three `IdentDistrib`s between the conditional law of each and the law under `lawZ` of the paper's copy-expression `Y'(0)-Y'(i+1-k)`, `X'(j+1)-X'(0)`, `Y''(0)-Y''(1)`
  (CONVENTION, R4/M2: "independent copies independent of the events" is the statement that the conditional law of the triple is the product of the
  unconditional laws of the stated functions; the third identity compares `Y₁` with `Y`, which is the paper's `Y''` copy of `Y`; none is weaker).
- INHABITATION: OK (probe: `ν(face 1 0) = 1/3 > 0`, k=i=1, j=0; `cond` of a positive-measure event, `P(E) = ν/c > 0` by prop_4_5). AXIOMS OK. PROVIDER OK (Prop46 -> Prop46K/Ind/Dec, busemann `BdDictZ`, `Prop18YZ`).
- STATUS: PROVED

### cor_4_8
- SEAL OK. DECLARATION_FIDELITY: PASS (CONVENTION).
  Binders as prop_4_6 minus `Y₁`, `hY₁`, `hBZ`: S 5 (hBX, hBY, hk, hki, hν), T 5, R 2, E 0.
  The paper conditions on the σ-algebra generated by all `E^k_ij` and `(A,B)`. The `E^k_ij` (i ≥ k ≥ 1, j ≥ 0) are pairwise disjoint (the pair `(L(τ), step at τ)` is
  determined by the path) and, by Prop 4.5, of total mass `Σ ν(-i,j)·#{k ≤ i}/ν(1,-1) = 1`; `(A,B)` is a function of which atom occurs, namely `(i+1-k, j+1)` on `E^k_ij`.
  So conditioning on the σ-algebra is conditioning on the atoms of positive probability (`ν(-i,j) > 0`), on which `(A,B)` is the constant `(i+1-k, j+1)`; the Lean
  statement is exactly the atomwise law identity `cond lawZ E ∘ (X0 - X(-1))⁻¹ = (lawZ ⊗ lawZ) ∘ (-Y p.1 (i+1-k) + X p.2 (j+1))⁻¹`, with `Y', X'` the two coordinates of
  the product measure (mutually independent copies, independent of the events). Equivalent to the source (covered by R4 P3 packet).
- INHABITATION OK (probe). AXIOMS OK. PROVIDER OK.
- STATUS: PROVED

### prop_2_1
- SEAL OK. DECLARATION_FIDELITY: PASS. Binders: W, X, Y (T), hX, hY (R), hBX, hBY (S, LDP). S 2, T 3, R 2, E 0.
  `∃ c_ℓ > 0` (before the two asymptotics, shared witness, EXACT). `Ψ - (1 - c_ℓ y^{dL/2}) = o(y^{dL/2})` as `y ↓ 0` (`𝓝[>] 0`) is equivalent to `Ψ = 1 - c_ℓ y^{dL/2}(1+o(1))` since
  `c_ℓ ≠ 0` (CONVENTION). `Φ` coefficient `σR/σL · c_ℓ` EXACT (PDF p. 18). `laplacePsi y = charFunG (i y) = E[e^{y X(1)}]` (LDP), `laplacePhi` likewise. `dL (gammaOf W)`: `γ = √((4/π)arccos(-ρ))`
  is the unique `γ ∈ (0,√2)` with `ρ = -cos(γ²π/4)` for `ρ ∈ (-1,0)` (EXACT given (1.9)-(1.10)). `W.sigmaL/R` = square root of the variances (paper (1.7)).
- INHABITATION OK. AXIOMS OK. PROVIDER OK: `Prop21Final` is `prop_2_1_of_funceq_lemma53` applied to the sealed `prop_4_3_ldp` and `Lemma53.lemma_5_3_bound`; the Prop packages
  `FuncEqStatement`/`CoreHyp` are discharged (`coreHyp_of_weights` is the non-vacuity/instantiation lemma; `DominationProp`/`APathBound` are proved in `Lemma53/`).
- STATUS: PROVED

### prop_5_7_extension
- SEAL: OK (empty diff vs `8a87e41`: sealed at freeze with `by exact`, AUTO-13/AUTO-2; manifest SEALED; ABI match).
- DECLARATION_FIDELITY: PASS. Binders: r₀, hr₀ (T/S "Fix r₀ > 0"), S (T), h1h harmonic on `D°` (S (i)), h1c continuous on `D⁺` (S (i)), h2c continuity of `t ↦ S t` on `(-r₀,r₀)` (S (ii)),
  h2b bounded (S (ii)), h3 `S = o(|z|⁻¹)` on `D⁺` as `z → 0` (S (iii)). S 6, T 2, R 0, E 0. Conclusion `ContinuousOn S (insert 0 D⁺)` on the whole `r₀` (SAFE-STRONGER than "after possibly shrinking r₀").
  `S 0` is not free: `h2c` includes `t = 0`, so the real-axis value at 0 is pinned. `halfDiskOpen = {Im>0, 0<|z|<r₀}`, `halfDiskPunctured = {Im ≥ 0, 0<|z|<r₀}` EXACT.
  Mathlib `HarmonicOnNhd` on an open set, real-valued, real inner product on ℂ: matches "harmonic".
- INHABITATION: OK (e.g. S = 0, S = Re z, S = Re(z²)-type functions satisfy (i)-(iii); hypotheses are the paper's, `D⁺ ∌ 0`). AXIOMS OK. PROVIDER OK (`Infrastructure/Harmonic/Prop57`, 365 lines + 7 Harmonic modules).
- STATUS: PROVED

### prop_5_7_gradient
- SEAL OK (as above). DECLARATION_FIDELITY: PASS. Binders as above plus `ξ ∈ (0,1)` (S (iv)) and `h4 : ∃ C, ∀ t∈(-r₀,r₀), |S t| ≤ C|t|^ξ` (S (iv)). S 8, T 3, R 0, E 0.
  Conclusion `∃ r₁ ∈ (0, r₀], ∃ C > 0, ∀ y ∈ (0,r₁), ‖∇S(iy)‖ ≤ C y^{ξ-1}` (EXACT, shrinking made explicit per AUTO-4; the constant `C` of (iv) and of (5.26) are separate, as in the paper).
  `gradient` is the Euclidean gradient (checked with `pp.explicit`).
- INHABITATION OK (e.g. `S(z) = Re(-i z)^ξ`-type harmonic functions; S = 0 for the trivial case). AXIOMS OK. PROVIDER OK.
- STATUS: PROVED

### thm_1_9_va
- SEAL OK. DECLARATION_FIDELITY: PASS. Binders: W, X (T), hX (R), hB (S, LDP Busemann function of Prop 1.5). S 1, T 2, R 1, E 0.
  `∃ c_L > 0` shared by (1.14)-(1.16) (EXACT per AUTO-7), `P(X(1)-X(0) < -k)`, `P(X(0)-X(-1) > k)`, `P(X(0)-X(-1) < -k)` as `lawZ.real` of the exact events, all `=o(k^{-dL/2})` as
  `k → ∞` over real `k`, constants `c_L`, `c_L σLσR/(2ν(1,-1))`, `-ρ c_L σLσR/ν(1,-1)` (EXACT, (1.17) substituted).
- INHABITATION OK. AXIOMS OK. PROVIDER OK (`Sec5/Thm19va` -> assembly through `Prop21Final` (sealed prop_2_1/prop_4_3_ldp/prop_4_5/cor_4_8) + Tauberian via DLQG1 Karamata modules, AUTO-17).
- STATUS: PROVED

### thm_1_6_ldp
- SEAL OK. DECLARATION_FIDELITY: PASS (CONVENTIONS of R4 P1). Binders as thm_1_9_va: S 1, T 2, R 1, E 0.
  `∃ cR cL μR μL` with `IsNegStableSubordinatorLaw (dL/2) cR μR` (`α < 1` and strictly stable of skewness -1, exponent `c|u|^α(1 - iβ tan(πα/2) sign u)`: for `β = -1` this is the negative of a
  subordinator, checked: `E e^{-iuS} = exp(-t c'(iu)^α)` gives `cos(πα/2)|u|^α(1 + i tan(πα/2) sign u)`); `IsStrictStableLaw (dL/2) cL (-skL γ) μL`; and
  `TendstoInDistribution` of `busemannScalingPath (dL γ) (X ξ) k = (max k 1)^{-2/dL} X(⌊max k 1 · t⌋)` to `wholeLineGlueZero` with law `μR ⊗ μL` (independent halves) on the whole-line càdlàg space with
  DLQG1 local J₁ metric, `k → ∞` over reals. `skL`, `dL` EXACT; `gammaOf` as above; skewness sign checked against (1.15)-(1.17) (see above). `wholeLineGlue` puts `w(-s) = y(s-)`, i.e. the
  right-continuous reversal for the negative half (R4 P1). Scales existentially quantified (the paper does not name them).
- INHABITATION OK (`α = dL/2 ∈ (1/2,1)`, `α ≠ 1`; `Ldp.lean` derives `alpha_L_mem W`). AXIOMS OK. PROVIDER OK (`LdpFinal`: conditional `thm_1_6_ldp_of_thm_1_9` discharged by the sealed
  `thm_1_9_va W X hX hB`; `thm_1_6_ldp_of_tails` takes tails that are produced by it).
- STATUS: PROVED

## Findings

No FAIL. No EXCESS or uncovered WEAKER. Notes (none blocking):
1. The theorems quantify over every measurable version of the Busemann functions (SAFE-STRONGER than a fixed version); `hX`, `hY`, `hY₁` are the R4/P3 convention.
2. `prop_4_3_*` add `G ≠ 0`, `H ≠ 0` and `Summable` as conclusions (SAFE-STRONGER; needed to read the negative powers and the sum).
3. `prop_5_7_extension` proves continuity on all of `r₀` (SAFE-STRONGER than "after shrinking").
4. `IsStrictStableLaw` allows `β ∈ [-1,1]` (paper: `(-1,1)`), but the uses have `β = -skL ∈ (-1,1)` (since `ρ ∈ (-1,0)`) and `β = -1` (subordinator), so this is a convention, not a weakening of the stated claim.
5. `cor_4_8` is formalized atomwise (equivalent as explained above).
