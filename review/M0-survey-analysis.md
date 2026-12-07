# M0 survey: analytic infrastructure (Appendix A, §5, §6, Thm 1.6 FCLT, §8 Donsker)

Read-only survey, 2026-12-07. Paper locators are `paper.txt:Lx`. Mathlib = pin 9d581dff (v4.36.0-rc2) at
`/home/ewain/bipolar-busemann/.lake/packages/mathlib/Mathlib` (abbreviated `ML/`). DLQG1 = `/home/ewain/ext-src/dlqg1`
(`DirectedDistances.*`, abbreviated `DD/`). UST = `/home/ewain/directed-distance-ust` (`DirectedUST.*`). Closure numbers are
from `tools/closure/clos.py` (mods = DLQG1 modules dragged in, lines = their total length). Line-count estimates for BUILD
are for Lean code including statements, +-40%.

## 0. Headline findings

1. **The appendix numbering of this paper does not match DLQG1's Appendix A.** DLQG1 A.1-A.6 (holomorphic_asymptotic, tauberian,
   tauberian_above_one, positive_sine, abel, riemann) are the BG25 *characteristic-function Tauberian* lemmas. Our Appendix A.1-A.8
   (paper.txt:L5223-5733) are elementary lemmas on Q(z)=sum q(k)e^{izk}: absolute/uniform convergence on a strip (A.1), |Q(t)-1|<=C|t|^a (A.2),
   lattice span (A.3), Re eps>=0 (A.4), Re eps>0 off the real line (A.5), Im eps>=0 for mean zero X>=-1 (A.6), |eps(z)|>=c|z|^2 (A.7), local
   holomorphic log with 2log|z|-C<=Re L<=log|z|+C and bounded Im (A.8). **None of them exists in DLQG1, UST or Mathlib; all 8 are BUILD** (each small to
   medium, ~2000 lines in total). DLQG1's Tauberian machinery corresponds instead to **our Lemma 5.9 and Lemma 6.11**, which are *Laplace-transform*
   Tauberian statements (E e^{-yZ}), not the characteristic-function statements DLQG1 states. The internal DLQG1 lemma chain is reusable (ADAPT).
2. **Mathlib at the pin has most of the analytic API but not the half-plane harmonic analysis.** Present: `HarmonicAt/HarmonicOnNhd`, disk Poisson formula
   (`HarmonicOnNhd.circleAverage_poissonKernel_smul`), mean value, Re/Im/log-norm of analytic functions harmonic, harmonic conjugate on balls
   (`HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`), removable singularity (`differentiableOn_update_limUnder_of_isLittleO`), Cauchy estimates, the Abel limit
   theorem, `Complex.exp` covering map and `Complex.exists_continuousOn_eqOn_exp_comp` (continuous logs on simply connected open sets), Lévy continuity, Prokhorov,
   CLT, continuous mapping/Slutsky, `Real.Gamma` (reflection, recursion), Brownian motion definitions. Absent: Poisson integral on a half-plane/half-disk and its
   boundary continuity, Schwarz reflection for harmonic functions, Laurent expansion of harmonic functions on annuli, Tauberian/regular variation, stable laws,
   Skorokhod space, Donsker, Lévy processes.
3. **Prop 5.7 (Poisson/boundary-continuity/gradient bound on a half-disk) is the largest single analytic BUILD** (~1500-2500 lines) and is used 4 times (Props 5.5, 5.6, 6.8, 6.9).
4. **Heavy-tailed FCLT (Thm 1.6) is the largest gap overall.** DLQG1 provides generic *ingredients* (skewed-stable scalar and block fdd convergence for any index nu>0 with sign-dependent
   constants; tightness of scaled partial-sum windows for nu in (0,1) and (1,2); the local J1 metric on whole line, gluing, local-law criterion) but its process-level assembly
   (`Recursive/Busemann*Limit*`) is hard-wired to triangulations (closure >=380 modules). UST has a full generic assembly (`HeavyTail/*`, 6081 lines) but **hard-wired to the 3/2
   spectrally-positive case with equal constants on the two halves**, and it imports triangulation-specific `DirectedUST.Frozen.*` files and 66 DLQG1 Probability modules. We need
   alpha in (1/2,1) one-sided (LDP, subordinator) and alpha in (1,3/2) spectrally positive on the right half plus a *two-sided* skewed stable on the left half, with different
   half-line limit laws. Estimate 4000-7000 new/adapted lines.
5. DLQG1 `thm_busemann_conv` is triangulation-specific (exponents 2/3, 4/3 fixed, symmetric negative half, identified IID code measure); closure 1228 modules / 411k lines. Pattern only.
6. Donsker (free, planar, in `C(R>=0, R x R)`) is already vendored in bipolar-busemann (`BipolarBusemann.Infrastructure.Walk.Donsker.*`, importable); the Wiener measure/Brownian existence likewise.

## 1. Mathlib inventory (pin 9d581dff)

### 1.1 Harmonic functions, Poisson, mean value, Cauchy-Riemann

| Need | Declaration | File |
|---|---|---|
| harmonic predicate | `def InnerProductSpace.HarmonicAt (f) (x) := (ContDiffAt ℝ 2 f x) ∧ (Δ f =ᶠ[𝓝 x] 0)`; `HarmonicOnNhd f s := ∀ x ∈ s, HarmonicAt f x` | ML/Analysis/InnerProductSpace/Harmonic/Basic.lean:41,48 |
| closed-ball regularity | `structure HarmonicContOnCl (f : E → F) (s : Set E) : Prop`; `HarmonicContOnCl.continuousOn_ball`, `.mk_ball` | .../Harmonic/HarmonicContOnCl.lean:34 |
| algebra | `HarmonicAt.add/sub/neg/const_smul`, `HarmonicOnNhd.mono`, `harmonicAt_congr_nhds`, `isOpen_setOfPred_harmonicAt` | Harmonic/Basic.lean |
| Re/Im/log of holomorphic is harmonic | `AnalyticAt.harmonicAt_re : AnalyticAt ℂ f x → HarmonicAt (fun z => (f z).re) x`; `AnalyticAt.harmonicAt_im`; `AnalyticAt.harmonicAt_conj`; `AnalyticAt.harmonicAt_log_norm` | Harmonic/Constructions.lean:55,61,68,110 |
| harmonic => analytic | `HarmonicAt.analyticAt (hf : HarmonicAt f x) : AnalyticAt ℝ f x`; `HarmonicAt.differentiableAt_complex_partial`, `.analyticAt_complex_partial` | Analysis/Complex/Harmonic/Analytic.lean:136,32,61 |
| harmonic conjugate (balls only) | `InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (hf : HarmonicOnNhd f (ball z R)) : ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball z R) ∧ (ball z R).EqOn (fun z ↦ (F z).re) f` | Complex/Harmonic/Analytic.lean:71 |
| mean value | `HarmonicOnNhd.circleAverage_eq`, `HarmonicContOnCl.circleAverage_eq` | Complex/Harmonic/MeanValue.lean:67,95 |
| Poisson kernel (disk) | `noncomputable def poissonKernel (c w z : ℂ) : ℝ := (‖z - c‖ ^ 2 - ‖w - c‖ ^ 2) / ‖(z - c) - (w - c)‖ ^ 2`; `herglotzRieszKernel c w z := ((z - c) + (w - c)) / ((z - c) - (w - c))`; `poissonKernel_eq_re_herglotzRieszKernel` | Analysis/Complex/Poisson.lean:36,54,73 |
| Poisson integral formula (representation only) | `HarmonicOnNhd.circleAverage_poissonKernel_smul (hf : HarmonicOnNhd f (closedBall c R)) (hw : w ∈ ball c R) : Real.circleAverage (poissonKernel c w • f) c R = f w`; same for `HarmonicContOnCl` (ball) | Complex/Harmonic/Poisson.lean:92,103 |
| Liouville | `InnerProductSpace.bounded_harmonic_on_complex_plane_is_constant` | Complex/Harmonic/Liouville.lean:49 |
| Cauchy estimate | `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (hR : 0 < R) ...` | Analysis/Complex/Liouville.lean:76 |
| removable singularity | `Complex.differentiableOn_update_limUnder_of_isLittleO`, `..._of_bddAbove`, `tendsto_limUnder_of_differentiable_on_punctured_nhds_of_isLittleO` (f =o((z-c)^-1)) | Analysis/Complex/RemovableSingularity.lean:70,101,111 |
| conformal | `isConformalMap_complex_linear`, `isConformalMap_iff_is_complex_or_conj_linear` | Analysis/Complex/Conformal.lean |

**Not in Mathlib:** Poisson integral on the upper half-plane (definition, harmonicity, boundary continuity for continuous bounded data), Schwarz reflection principle for harmonic
functions, Laurent-type expansion of harmonic functions on annuli ([ABR01, Thm 9.17]), harmonic maximum principle, `|∇Re F| = |∇Im F|` (Cauchy-Riemann at the gradient level; trivial from
`fderiv` of `Complex.reCLM ∘ F` but not stated), gradient estimate for harmonic functions (derived from Cauchy estimates). No `Complex` Cauchy-Riemann lemma by that name (grep of "CauchyRiemann"
finds only conformal-map statements).

### 1.2 Complex logarithm, continuous lifts, covering maps

| Need | Declaration | File |
|---|---|---|
| principal log | `Complex.log`, `log_re (x) : x.log.re = Real.log ‖x‖`, `log_im (x) : x.log.im = x.arg`, `exp_log`, `Complex.slitPlane`, `continuousAt_clog (h : x ∈ slitPlane)`, `ContinuousOn.clog`, `Complex.arg`, `abs_arg_le_pi_div_two_iff : |arg z| ≤ π/2 ↔ 0 ≤ re z`, `exp_eq_one_iff : exp x = 1 ↔ ∃ n : ℤ, x = n * (2 * π * I)` | Analysis/SpecialFunctions/Complex/Log.lean:33-35,41,142,249-282; Arg.lean:394 |
| continuous branch of log on simply connected open set | `theorem Complex.exists_continuousOn_eqOn_exp_comp (hUc : IsSimplyConnected U) (hUo : IsOpen U) {g : X → ℂ} (hgc : ContinuousOn g U) (hU₀ : 0 ∉ g '' U) : ∃ f : X → ℂ, ContinuousOn f U ∧ EqOn (exp ∘ f) g U` (also `exists_continuousOn_pow_eq`) | Analysis/Complex/BranchLogRoot.lean:36,66 |
| exp is a covering map | `Complex.isCoveringMap_exp : IsCoveringMap fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})`, `Complex.isCoveringMapOn_exp` | Analysis/Complex/CoveringMap.lean:43,46 |
| path/homotopy lifting | `IsCoveringMap.exists_path_lifts`, `IsCoveringMap.liftPath`, `liftHomotopy`, `monodromy_theorem`, `IsCoveringMap.existsUnique_continuousMap_lifts [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]` | Topology/Homotopy/Lifting.lean:217,258,310,153,489 |
| simply connected | `IsSimplyConnected s := SimplyConnectedSpace s`; convex sets are contractible (`ContractibleSpace`) hence `SimplyConnectedSpace.ofContractible` | AlgebraicTopology/FundamentalGroupoid/SimplyConnected.lean:82,137 |

Note: the lift in Mathlib is only *continuous*; holomorphy of the lift needs a short argument (local inverse of exp, or differentiate `exp ∘ f = g`). Open-set hypothesis excludes the
closed half-disk with boundary, so Lemmas 6.5/6.6 (extension of L_zeta to the real segments) still need the paper's sector argument (connectedness + discrete 2πiZ).

### 1.3 Probability

| Need | Declaration | File |
|---|---|---|
| characteristic function | `charFun (μ : Measure E) (t : E) : ℂ := ∫ x, exp (⟪x, t⟫ * I) ∂μ`; `continuous_charFun`; Taylor `iteratedDeriv_charFun`, `taylor_charFun_two` | MeasureTheory/Measure/CharacteristicFunction/Basic.lean:130; TaylorExpansion.lean |
| Lévy continuity | `ProbabilityMeasure.tendsto_iff_tendsto_charFun : Tendsto μ atTop (𝓝 μ₀) ↔ ∀ t : E, Tendsto (fun n ↦ charFun (μ n) t) atTop (𝓝 (charFun μ₀ t))`; `tendsto_of_tendsto_charFun`; `tendstoInDistribution_iff_tendsto_charFun`; `isTightMeasureSet_of_tendsto_charFun` | MeasureTheory/Measure/LevyConvergence.lean:44,201,214,251 |
| Prokhorov | `isCompact_closure_of_isTightMeasureSet`, `isTightMeasureSet_of_isCompact_closure` | MeasureTheory/Measure/Prokhorov.lean:530,636 |
| continuous mapping, Slutsky | `TendstoInDistribution.continuous_comp`, `TendstoInDistribution.prodMk_of_tendstoInMeasure_const`, `TendstoInDistribution.add_of_tendstoInMeasure_const` | MeasureTheory/Function/ConvergenceInDistribution.lean:136,309,341 |
| complex MGF analytic | `analyticOnNhd_complexMGF : AnalyticOnNhd ℂ (complexMGF X μ) {z \| z.re ∈ interior (integrableExpSet X μ)}`; `differentiableOn_complexMGF`; `complexMGF_mul_I` (char fn = complexMGF at it) | Probability/Moments/ComplexMGF.lean:178,185,116 |
| CLT | `tendstoInDistribution_inv_sqrt_mul_sum` | Probability/CentralLimitTheorem.lean:77 |
| Brownian motion | `IsPreBrownianReal`, `IsBrownianReal` (structures), `HasIndepIncrements.isPreBrownianReal_of_hasLaw`, `IsBrownianReal.smul/shift/neg`. Existence is NOT in Mathlib (vendored `exists_wiener`, `isBrownianReal_wB`, see §4) | Probability/BrownianMotion/Basic.lean:75,302 |
| strong law | `ProbabilityTheory.strong_law_ae` (Probability/StrongLaw.lean) | |
| cadlag | `structure IsCadlag (f : X → Y)` (right-continuous + left limits), `Continuous.isCadlag`, `IsCadlag.continuous_comp` -- **only the predicate; no Skorokhod topology/metric** | Topology/Order/Cadlag.lean:104 |
| elementary | `Real.norm_exp_I_mul_ofReal_sub_one_le {x : ℝ} : ‖.exp (.I * x) - (1 : ℂ)‖ ≤ ‖x‖` | Analysis/SpecialFunctions/Trigonometric/Bounds.lean:286 |

**Not in Mathlib:** stable laws, Lévy processes, Skorokhod topology, Donsker, Tauberian/Karamata/regular variation (grep for Karamata, tauberian, regularly varying, Skorokhod, Donsker: no hits except the cadlag predicate).

### 1.4 Gamma and analysis odds and ends

`Real.Gamma_pos_of_pos`, `Real.Gamma_add_one (hs : s ≠ 0) : Gamma (s + 1) = s * Gamma s`, `Real.Gamma_mul_Gamma_one_sub (s) : Gamma s * Gamma (1 - s) = π / sin (π * s)`,
`Complex.Gamma_mul_Gamma_one_sub` (Analysis/SpecialFunctions/Gamma/Basic.lean:410,443; Beta.lean:398,491). Abel limit theorem: `Complex.tendsto_tsum_powerSeries_nhdsWithin_stolzSet`
(Analysis/Complex/AbelLimit.lean:162). No Chebyshev bound `|sin kt| <= k sin t` (trivial by induction); `Polynomial.Chebyshev` exists (RingTheory/Polynomial/Chebyshev.lean).
Triangle-equality for sums: use `sameRay_iff_norm_add` (strict convexity of ℂ, Analysis/Convex/StrictConvexSpace.lean:192), a finite-sum version must be assembled (A.3).

## 2. DLQG1 (`/home/ewain/ext-src/dlqg1`, module prefix `DirectedDistances`)

Already-allowed set (`bipolar-busemann/BipolarBusemann/Infrastructure/DLQG1Imports.lean`): DirectedPath.{Separator,LongestDistance,Acyclic}, PlanarMap.{CombinatorialMap,
CombinatorialMapEulerBound,BipolarBoundaryData,PlanarFaceCycleSpace,MirrorMap,GeneralEndpointGeodesic,FiniteBipolarBoundary,PermutationSplice}, Probability.{BSLocalCriterionSubspace,
BSLocalCylinderMeasurable,FiniteAlphabetHoeffding,CountableMarkovTrajectory,IIDHewittSavage,CutIndependence,IndependenceTwoSided,ShiftIndependenceInduction,RenewalCountDichotomy,
CountableRegenerationAssembly}. **None of these helps the analytic part.** Everything below needs a new orchestrator decision (closure > 10 modules for the large ones).

### 2.1 Tauberian statements (Paper layer = `DD/Paper/AppendixA/*`; provider = `DD/PaperProofs/AppendixA/*`). All GENERIC (no triangulation content)

`Real.Gamma`-form constants; closures verified to contain only `DirectedDistances.Tauberian.*` + `PaperProofs.AppendixA.*` modules (no planar-map code).

- **A.1 `holomorphic_asymptotic`** (`Paper/AppendixA/HolomorphicAsymptotics.lean`; closure of `PaperProofs.AppendixA.HolomorphicAsymptotics`: 9 mods / 1145 lines):
  `∀ (ψ : ℂ → ℂ) (_hcont : ContinuousOn ψ (closedBall (0 : ℂ) 1)) (_hholo : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1)) (ν : ℝ) (_hν₀ : 0 < ν) (_hν₁ : ν < 1) (c : ℂ) (_hc : c.re ≠ 0),
  (fun t : ℝ => ψ (Complex.exp ((t : ℂ) * Complex.I)) - 1 - (if 0 < t then c else starRingEnd ℂ c) * (((|t| : ℝ) ^ ν : ℝ) : ℂ)) =o[𝓝[≠] (0 : ℝ)] (fun t : ℝ => (|t| : ℝ) ^ ν) →
  let b : ℝ := c.re / Real.cos (Real.pi * ν / 2); b ≠ 0 ∧ (fun r : ℝ => ψ (((1 - r : ℝ) : ℂ)) - 1 - (b : ℂ) * (((r ^ ν : ℝ)) : ℂ)) =o[𝓝[>] (0 : ℝ)] (fun r : ℝ => r ^ ν)`.
  Core: `Tauberian.radial_asymptotic_of_boundary` (`Tauberian/PoissonBoundary.lean:487`), disk Poisson, **not** the half-disk lemma we need. Not used by our paper.
- **A.2 `tauberian`** (`Paper/AppendixA/Tauberian.lean`, 34 mods / 4541): `∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℕ) (_hX : Measurable X) (ν : ℝ) (_hν₀ : 0 < ν) (_hν₁ : ν < 1) (c : ℂ) (_hc : c.re ≠ 0),
  (fun t : ℝ => (∫ ω, Complex.exp ((t : ℂ) * Complex.I) ^ X ω ∂μ) - 1 - (if 0 < t then c else starRingEnd ℂ c) * (((|t| : ℝ) ^ ν : ℝ) : ℂ)) =o[𝓝[≠] (0 : ℝ)] (fun t : ℝ => (|t| : ℝ) ^ ν) →
  let a : ℝ := -(c.re / Real.Gamma (1 - ν)) / Real.cos (Real.pi * ν / 2); c.re < 0 ∧ 0 < a ∧ (fun R : ℝ => μ.real {ω | R < (X ω : ℝ)} - a * R ^ (-ν)) =o[atTop] (fun R : ℝ => R ^ (-ν))`.
  Also `real_tauberian_below_one` (`RealTauberianBelowOne.lean`, X : Ω → ℝ, 0 ≤ X a.s., 38 mods / 4879 lines via PaperProofs; 40 mods through the Paper wrapper).
- **A.3 `tauberian_above_one`** (`TauberianAboveOne.lean`, 38 mods / 5275): same shape with hypotheses `(c₁ : ℝ) (_hc₁ : 0 < c₁) (c₂ : ℂ) (_hc₂ : c₂.im ≠ 0)`, expansion
  `E e^{itX} - 1 - c₁ I t - (if 0 < t then c₂ else conj c₂)|t|^(1+ν) = o(|t|^(1+ν))`, conclusion `c₂.im < 0 ∧ 0 < a ∧ (fun R => μ.real {ω | R < X ω} - a * R ^ (-ν - 1)) =o[atTop] (R ^ (-ν - 1))`
  with `a = -(ν / Γ(1-ν)) / cos(πν/2) * c₂.im`. `real_tauberian_above_one`: 46 mods / 6064 lines.
- **A.4 `positive_sine`**, **A.5 `abel`**, **A.6 `riemann`**: sine-series/Abel/Riemann-integral lemmas of BG25 (8-20 mods; `Abel`: 8 mods / 583 lines; `Riemann`: 12 mods / 1470). Statements are about
  `f : ℕ → ℝ` with tail ratio converging; **not used by our paper's proof structure** (our appendix is elementary and avoids them).
- **Prop 6.1 `Section6.tauberian_characteristic`** (`Paper/Section6/Tauberian.lean`): conjunction of A.2 and A.3 for `X : Ω → ℕ` (47 mods / 6238). Generic.
- Section 6 other items (`prop_asympt_exp`, `prop_asympt_exp2`, `lem_*_relating`, `prop_*_recursive_equation`, `lem_y_not_const`, `lem_nonreal2`): triangulation-specific (closure 1226 mods). Pattern only
  (they use the 3-term algebraic equation with fixed exponents 2/3, 4/3 and **no harmonic-function/half-disk argument**; DLQG1 never needed our Prop 5.7).

**Laplace-form pieces inside DLQG1 `Tauberian/` that serve our Lemma 5.9/6.11 (all generic, f : ℕ → ℝ, 0 ≤ f, HasSum f 1):**
- `Tauberian.tendsto_tail_laplace_of_pgf_defect {f} (hf : ∀ n, 0 ≤ f n) (hs : HasSum f 1) {ν η : ℝ} (hlim : Tendsto (fun r : ℝ => (1 - ∑' k, f k * (1 - r) ^ k) / r ^ ν) (𝓝[>] (0 : ℝ)) (𝓝 η)) : Tendsto (fun s : ℝ => s ^ (1 - ν) * (∑' k : ℕ, (∑' j : ℕ, f (j + (k + 1))) * Real.exp (-s * (k : ℝ)))) (𝓝[>] (0 : ℝ)) (𝓝 η)` (`LaplaceFromBoundary.lean:58`; closure 13 mods / 1832).
  Note `1 - e^{-y} = r`, so E e^{-yZ} = 1 - C y^ν + o is converted by y ~ r.
- `Tauberian.tendsto_partial_sum_range_of_laplace_power_limit (a : ℕ → ℝ) (ha₀ : ∀ n, 0 ≤ a n) (ha₁ : ∀ n, a n ≤ 1) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hlim : Tendsto (fun s : ℝ => s ^ τ * (∑' n : ℕ, a n * Real.exp (-s * (n : ℝ)))) (𝓝[>] (0 : ℝ)) (𝓝 η)) : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, a n) / (N : ℝ) ^ τ) atTop (𝓝 (η / Real.Gamma (τ + 1)))` (Karamata, `KaramataTauberian.lean:199`; 7 mods / 1172).
- `Tauberian.tendsto_density_of_antitone_partial_sum_power {a : ℕ → ℝ} (ha : Antitone a) {C τ : ℝ} (hB : Tendsto (fun N : ℕ => (∑ k ∈ range N, a k) / (N : ℝ) ^ τ) atTop (𝓝 C)) : Tendsto (fun N : ℕ => a N / (N : ℝ) ^ (τ - 1)) atTop (𝓝 (τ * C))` (`MonotoneDensity.lean:196`; 7 mods / 903).
- `Tauberian.tendsto_tail_power_of_boundary_expansion` (`TauberianPower.lean:55`, characteristic-function hypothesis; whole chain 31 mods / 4202) is the template: its proof body after `tail_laplace_of_boundary_expansion` is exactly the Laplace->tail chain we need.
- `Tauberian.probability_real_tail_isLittleO_of_fiber_tail` (`TailPowerTransfer.lean:123`, 10 mods) transfers an ℕ-tail asymptotic to a real-threshold tail `μ.real {ω | R < X ω}`.
- Higher-order (1+nu) chain: `HigherOrderBoundary.first_moment_of_higher_order_boundary` (4 mods / 677), `normalized_tail_coefficients` (`TailGeneratingFunction`), `normalized_tail_boundary_expansion` (`NormalizedBoundary.lean:187`, 4 mods / 743), `IntegratedTailTransfer` (32 mods). All stated with the circle boundary expansion; Laplace analogues must be written.
- `Probability.exists_powerTailBound` (`PowerTailBounds.lean:24`, Mathlib-only, 1 module / 661 lines): from `x^ν P(x<Y) → cPlus` and `x^ν P(x<-Y) → cMinus` get `∃ C > 0, ∀ x ≥ 1, P.real {ω | x < |Y ω|} ≤ C * x ^ (-ν)`.
  Also `tail_first_moment_power_tail_bound`, `truncated_{first,second}_moment_power_tail_bound`.

### 2.2 Generic probability ingredients for the FCLT (all `DirectedDistances.Probability.*`; every closure below contains only `Probability.*` modules)

| Declaration | File | Closure | Notes |
|---|---|---|---|
| `tendsto_charFun_skewStable_pow {μ : Measure ℝ} {κp κm : ℂ} {ν : ℝ} (hν : 0 < ν) (hexp : (fun t ↦ charFun μ t - (1 - (if 0 ≤ t then κp else κm) * (\|t\| ^ ν : ℝ))) =o[𝓝 0] (fun t ↦ \|t\| ^ ν)) (t : ℝ) : Tendsto (fun n : ℕ ↦ charFun μ ((n : ℝ) ^ (-1 / ν) * t) ^ n) atTop (𝓝 (Complex.exp (-((if 0 ≤ t then κp else κm) * (\|t\| ^ ν : ℝ)))))` | SkewedStableCLT.lean:17 | 2 mods / 339 | **general ν, general sign-dependent κ**; also `tendsto_charFun_skewStable_sum`, `exists_skewStableLaw_tendstoInDistribution` (needs `0 < κp.re ∧ 0 < κm.re`) |
| `tendsto_skewStable_processVector_law` (fdd of cumulative sums, product of block laws; hexp as above) | SkewedStableProcessFdd.lean:143 | 9 mods / 1152 | generic fdd |
| `exists_skewStable_blockVector_limit`, `tendsto_skewStable_blockVector_law`, `tendsto_charFun_skewStable_multiBlock` | SkewedStableLimitExists/MultiBlock | 8 / 947; 5 / 668 | |
| `scaledPartialSumWindow_isTight_lt_one' (P) (X) (hX) (hind : iIndepFun X P) (hident) {ν C T} (hν0 : 0 < ν) (hν1 : ν < 1) (hC : 0 < C) (hTail : ∀ x : ℝ, 1 ≤ x → P.real {ω \| x < \|X 0 ω\|} ≤ C * x ^ (-ν)) (hT : 0 < T) : IsTightMeasureSet (Set.range fun n : ℕ => P.map (scaledPartialSumWindow X ν n hT))` | ScaledWindowModulusGtOne.lean:20 | 34 mods / 12315 | **tightness in J1 windows, ν in (0,1), no centering** |
| `scaledPartialSumWindow_isTight_gt_one (...) (hν1 : 1 < ν) (hν2 : ν < 2) (hC : 0 < C) (hTail ...) (hint : Integrable (X 0) P) (hmean : ∫ ω, X 0 ω ∂P = 0) (hT : 0 < T) : IsTightMeasureSet (...)` | same:986 | 34 / 12315 | **ν in (1,2), mean zero** |
| `heavyTail_maximal {xi} (hmeas) (hind) (hid) (alpha C : ℝ) (ha0 : 0 < alpha) (ha2 : alpha < 2) (hC : 0 < C) (htail : ∀ x : ℝ, 1 ≤ x → P.real {ω \| x < \|xi 0 ω\|} ≤ C * x ^ (-alpha)) (hcenter : (∀ t : ℝ, 0 ≤ t → ∫ ω, Set.indicator {ω \| \|xi 0 ω\| ≤ t} (xi 0) ω ∂P = 0) ∨ (1 < alpha ∧ Integrable (xi 0) P ∧ ∫ ω, xi 0 ω ∂P = 0)) : ∃ C' : ℝ, 0 < C' ∧ ∀ k : ℕ, 1 ≤ k → ∀ A : ℝ, 1 ≤ A → P.real {ω \| ∃ j ≤ k, A * (k : ℝ) ^ (1 / alpha) < \|∑ i ∈ Finset.range j, xi i ω\|} ≤ C' * A ^ (-alpha)` | HeavyTailMaximal.lean:576 | **1 mod / 743, Mathlib only** | key for Lemma 6.12 |
| `heavyTail_maximal_lt_one (... alpha ∈ (0,1), no centering ...)` | HeavyTailNoCenter.lean:207 | 3 mods / 1417 | for (5.46)-type bounds in LDP |
| `twoSidedWalk`, `twoSidedWalk_fluctuation`, `twoSidedWalk_max_le` | TwoSidedFluctuation.lean:21 | 2 / 918 | |
| local J1 space: `abbrev CadlagLocal := {x : Set.Ici (0 : ℝ) → ℝ // IsCadlag x}` (SkorokhodJ1LocalPositive:27), `noncomputable def j1LocalDist`, `abbrev CadlagLocalZero := {x : CadlagLocal // x.1 ⟨0, le_rfl⟩ = 0}` and `wholeLineGlueZero (p : CadlagLocalZero × CadlagLocalZero) : WholeLineCadlag` (left-limit reversal; WholeLineGlueLaw:40,44), `WholeLineCadlag := {f : ℝ → ℝ // IsCadlag f}` with metric/Borel/separable/Polish instances | WholeLineGlueLaw.lean; SkorokhodJ1WholeLineLocal.lean:23 | 45 mods / 13580 (WholeLineGlueLaw); 3 / 977 (WholeLineLocal) | generic. `continuous_wholeLineGlueZero`, `tendsto_probabilityProduct_map_wholeLineGlueZero` (gluing independent half laws) |
| `tendsto_of_tendsto_finiteCutoffWindows` (local-law criterion) | SkorokhodJ1LocalLawCriterionFinal.lean:104 | 39 / 11975 | |
| `floorStep_isCadlag (X : ℤ → ℝ) (a b : ℝ) (hb : 0 < b)` | SkorokhodFloorStep.lean:42 | 2 / 389 | |
| `symmetric_strict_stable_law_unique`, `spectrally_positive_stable_law_unique`, `stable_subordinator_law_unique` (for specific exponents/skew) | StrictStableLaws.lean | 1 / 161 | check parametrization; `spectrally_positive_stable_*` in StableNegativeMass (2 / 636) are generic in α |

### 2.3 Theorem 1.6 in DLQG1 (`Paper/Section1/BusemannConvergence.lean`) -- NOT generic

Verbatim conclusion of `thm_busemann_conv`: `∃ (a b : ℝ) (μL νL μS νS : ProbabilityMeasure CadlagLocalZero), LdpStableHalfLaw a μL ∧ SymmetricStableProcessLaw (2 / 3) a νL ∧ SdpStableHalfLaw b μS ∧ SymmetricStableProcessLaw (4 / 3) b νS ∧ Tendsto identifiedLDPScalingLaw atTop (𝓝 ((probabilityProduct μL νL).map wholeLineGlueZero)) ∧ Tendsto identifiedSDPScalingLaw atTop (𝓝 ((probabilityProduct μS νS).map wholeLineGlueZero))`.
Definitions (`PaperProofs/Section1/BusemannConvergenceIdentified.lean`): `StablePartitionLaw (Ψ : ℝ → ℂ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop := ∀ (k : ℕ) (t : Fin (k + 1) → Set.Ici (0 : ℝ)), (t 0 : ℝ) = 0 → Monotone t → ∀ u : Fin k → ℝ, (∫ x, Complex.exp (((∑ j, u j * (x.1.1 (t j.succ) - x.1.1 (t j.castSucc)) : ℝ) : ℂ) * I) ∂μ) = ∏ j, Complex.exp (-(((t j.succ - t j.castSucc : ℝ) : ℂ) * Ψ (u j)))` (generic); `LdpStableHalfLaw a` and `SdpStableHalfLaw b` fix `Ψ(u) = (a/2)|u|^(2/3)(1 + i√3 sign u)` and `(b/2)|u|^(4/3)(1 + i√3 sign u)` (specific); `SymmetricStableProcessLaw (α c) μ := 0 < α ∧ α ≤ 2 ∧ 0 < c ∧ StablePartitionLaw (fun u => (c : ℂ) * (|u| ^ α : ℝ)) μ` (symmetric only, no skewness). The proof is `Recursive/Busemann{WindowLimit,NegativeHalfLimit,WholeLineLimit}*` (~10k lines, closure 380-1120 mods). **Pattern only, never import.**
CORRESPONDENCE note (DLQG1 CORRESPONDENCE.md:22): the formal local-Skorokhod statement uses the left-limit reversal X((-t)-) for the negative half; the paper's X(-t) does not say so. We will inherit this convention if we reuse `wholeLineGlueZero` -- an author question (§7).

## 3. UST (`/home/ewain/directed-distance-ust`, module prefix `DirectedUST`; not a dependency)

**UST is not Mathlib-only.** Its HeavyTail library imports `DirectedDistances.Probability.*` (66 DLQG1 Probability modules + 4 DirectedPath modules for `TwoSided`) and the UST frozen files
`Frozen.Probability.{ScalingPath,EvalAt,IsStrictStableUpwardLevyLaw,...}` which pull `Frozen.Walk.Step/Step_vec/WalkPos/ListWalkAt`, `Frozen.Probability.{Eucl,KMTMoment,SignWalk}`. Closure of `HeavyTail.TwoSided`: 104 mods / 26257 lines
(DLQG1 66 mods / 19620 lines, UST 38 mods / 6637 lines). Vendoring needs decoupling `Basic.lean` (`scalingPath_eq`), `TwoSided.lean` (frozen `scalingPath` forms) and the result predicate from `Frozen.*`.

### 3.1 HeavyTail (`DirectedUST/Infrastructure/LimitTheory/HeavyTail/*`, 28 files, 6081 lines)

Key statements:
- Definitions (`Basic.lean`, 143 lines): `scalingPathR (x : ℤ → ℝ) (k : ℕ) : WholeLineCadlag := ⟨fun t => ((k+1:ℕ):ℝ) ^ (-(2/3:ℝ)) * x ⌊((k+1:ℕ):ℝ) * t⌋, ...⟩`, `halfPath`, `halfPathZero`, `tailKappa (c : ℝ) : ℂ := -(Complex.I * (c : ℂ)) * ∫ u in Set.Ioi (0 : ℝ), (Complex.exp (Complex.I * (u : ℂ)) - 1) * ((u : ℂ) ^ (-(3 / 2 : ℂ)))`, `psiKappa (κ : ℂ) (u : ℝ) : ℂ := (if 0 ≤ u then κ else star κ) * ((|u| ^ (3 / 2 : ℝ) : ℝ) : ℂ)`, `StablePartitionChar (κ : ℂ) (μ : Measure CadlagLocalZero) : Prop` (partition char. function = ∏ exp(-(Δt) psiKappa κ (u j))), `twoSidedWalk_telescope`. Note: **there is no `StablePartitionChar` file; it lives in Basic.lean:96.**
- `halfLine_fclt_pair` (`MeanZero.lean:275`): two independent i.i.d. mean-zero integrable sequences with the *same* upper tail `P(x ≤ ζ 0) - c x^(-3/2) = o(x^(-3/2))` and exponential lower tail converge (halfPathZero, `TendstoInDistribution ... id`) to one law μ with `DirectedUST.IsStrictStableUpwardLevyLaw (3/2) μ`.
- **`heavyTail_twoSided_fclt`** (`TwoSided.lean:149`, verbatim hypotheses): `(P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℤ → Ω → ℝ) (hmeas) (hind : iIndepFun ξ P) (hidPos : ∀ k : ℤ, 1 ≤ k → IdentDistrib (ξ k) (ξ 1) P P) (hidNeg : ∀ k : ℤ, k ≤ 0 → IdentDistrib (ξ k) (ξ 0) P P) (hintPos : Integrable (ξ 1) P) (hmeanPos : ∫ ω, ξ 1 ω ∂P = 0) (hintNeg ...) (hmeanNeg ...) (hlowPos : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : ℝ, 0 ≤ x → P.real {ω | ξ 1 ω ≤ -x} ≤ Real.exp (-(c₁ * x))) (hupNeg : ∀ᵐ ω ∂P, ξ 0 ω ≤ 1) (c : ℝ) (hc : 0 < c) (htailPos : (fun x : ℝ => P.real {ω | x ≤ ξ 1 ω} - c * x ^ (-(3 / 2 : ℝ))) =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (htailNeg : (fun x : ℝ => P.real {ω | ξ 0 ω ≤ -x} - c * x ^ (-(3 / 2 : ℝ))) =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) : ∃ μ : ProbabilityMeasure CadlagLocalZero, DirectedUST.IsStrictStableUpwardLevyLaw (3 / 2) μ ∧ TendstoInDistribution (fun (k : ℕ) (ω : Ω) => scalingPathR (fun j => twoSidedWalk ξ j ω) k) atTop wholeLineGlueZero (fun _ => P) ((μ : Measure CadlagLocalZero).prod (μ : Measure CadlagLocalZero))`.
- Frozen Thm 1.6 (UST `Frozen/Anchors/Thm_1_6.lean`): `theorem thm_1_6 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X) (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) : ∃ μ : ProbabilityMeasure CadlagLocalZero, IsStrictStableUpwardLevyLaw (3 / 2) μ ∧ TendstoInDistribution (fun k ω => scalingPath (X ω) k) atTop wholeLineGlueZero (fun _ => walkLaw) (μ.prod μ)` (`IsStrictStableUpwardLevyLaw α μ` is a structure: isProb, indepIncr, stationaryIncr, strictlyStable, nondegenerate, meanZero, upwardJumps).
- Coverage: **only α = 3/2, spectrally positive (upward), identical constant c on both halves, left half is the negated copy**. No general skewness, no subordinator (α < 1), no (1, 3/2) at other exponents, no two-sided jumps on one half. Scaling exponent 2/3 and the integrals/∫(e^{iu}-1)u^{-3/2} constants are baked in (3/2 occurs 5-57 times in each of JumpMass, WindowLimit, TailExpansion, WindowTight, MeanZero, TailBounds, ImproperIntegral, TwoSided, HalfLinePair, UnifIntegrable, Decomposition, LevyFields, HalfPathWindow).
- Exponent-free files (0 occurrences of 3/2, 2/3), ~2660 lines (with LevyRegular*): `CutoffGlue, JumpClosed, DampedRestrict, Glue, Cutoff, LocalContinuity, LocalEval, LocalZero, HalfLineRealization, HalfPathPartition, WindowRestrict, HalfPathFdd, Slutsky`, `LevyRegular` (germ 0-1 law for independent-increment processes, Mathlib-only, 376 lines), `LevyRegularStable`, `LevyRegularJ1`. These (window restriction/limit machinery, J1 openness, glue, Slutsky) transfer as is.
- Mathlib-only generic files in UST LimitTheory: `Concentration.lean` (526; mgf bound `E e^{θD} ≤ exp(mgfConst K θ^{3/2})` for D ≤ 1 mean zero with 3/2 lower tail: hard-wired 3/2), `HeavyMax*.lean` (3/2 version of the maximal inequality; DLQG1 `heavyTail_maximal` is the general-α version), `Absorb.lean`, `LevyRegular.lean`.

### 3.2 Thm 1.8 analytic core (`Internal/Thm18/*`, 1943 lines; `Internal/Section5/*`)

Not applicable: it solves the quadratic equations `F² + (R-2)F + 1 = 0`, `G² - (R+2)G + 1 = 0` (`GenFun.lean`: `AnalyticData f g`, `genFun`, `F_eq`, `G_eq`; `Expansion.lean`: `taylorRem_bound`, `genFun_taylor_bound`, 1-D Taylor of generating functions with moment hypotheses; `Quadratic.lean`: branch selection `Re w_F < 0`; `Tauberian.lean`: applies DLQG1 `tauberian_above_one` with ν = 1/2; `Transfer.lean`: `tail_transfer` (integer tail -> real tail) and `analytic_core`). Reusable templates only: `taylorRem_bound`/`genFun_taylor_bound` (pattern for Lemma 5.1/6.1 moment-domination), `tail_transfer` (generic, Mathlib+Asymptotics), `Y_tail`/`X_tail` pattern for applying DLQG1 Tauberian. No harmonic-function analysis anywhere in UST (grep: no Poisson/Harmonic).

### 3.3 Brownian, Donsker, Skorokhod in UST

Brownian: `Infrastructure/Brownian/{Wiener,LevyCiesielski,GaussianMax,GaussianLimit,Stopping,StrongMarkov,Rotation,Schauder,SchauderCovariance,Oscillation,Planar,BadCell,Cond3}`; the first nine are already vendored into bipolar-busemann (see §4). No Donsker theorem in UST (only `Internal/Walk/RunningMin.lean`, a Donsker-free hitting bound). Skorokhod: UST has no definitions of its own; it uses DLQG1's `CadlagLocal`, `CadlagLocalZero`, `WholeLineCadlag`, plus `Frozen/Probability/EvalAt.lean` (`def evalAt (t : ℝ) (x : CadlagLocalZero) : ℝ := x.1.1 ⟨max t 0, le_rfl⟩`) and `ScalingPath.lean`.

## 4. Already available through bipolar-busemann (importable now as `BipolarBusemann.Infrastructure.*`)

PROVENANCE.md rows: `Walk/IIDShift`, `Walk/StrongMarkov`, `Brownian/{Stopping,StrongMarkov,Rotation,Schauder,SchauderCovariance,GaussianMax,GaussianLimit,LevyCiesielski,Wiener}` vendored from UST @49cf5c9.
Also present (written in bipolar-busemann): `Brownian/{WienerPlanar,WienerProduct,Reflection,BesFeller,Bes3Kernel,DoobTransform,FddMarkov,KilledBM,BesFdd,OrthogonalBes}`; `Walk/Fluct/*` (ladder/persistence: `Persistence.lean` proves P[T > n] ≤ σ/(√2 ν₁² √(n+1)) for skip-free step laws, `LadderLaw`, `Renewal`, `Wald`, `Reversal`; relevant to Lemma 5.3 but not to the analytic list); `Walk/CondWalk/*`; `Probability/{HoeffdingMax,BlockHoeffding,MartingaleLowerBound,...}`.
**Donsker (`Walk/Donsker/*`, 20 files, ~2500 lines)**, verbatim main theorem (`ConvWalk.lean:155`):
`theorem tendstoInDistribution_polyWalk [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i)) (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) (hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P) (hX0 : P[X 0] = 0) (hY0 : P[Y 0] = 0) (hX2 : MemLp (X 0) 2 P) (hY2 : MemLp (Y 0) 2 P) {Z : Ω' → C(ℝ≥0, ℝ × ℝ)} (hZm : Measurable Z) (hZ0 : ∀ᵐ ω ∂P', Z ω 0 = 0) (hZ : ∀ (t : ℕ → ℝ≥0), Monotone t → ∀ (k : ℕ) (g : Fin k → ℝ × ℝ), HasLaw (fun ω ↦ ∑ j : Fin k, ...) (gaussianReal 0 (∑ j : Fin k, ... )) P') : TendstoInDistribution (fun (n : ℕ) ω ↦ polyWalk X Y n ω) atTop Z (fun _ ↦ P) P'`
with `polyWalk X Y n ω : C(ℝ≥0, ℝ × ℝ)`, `polyFun a n t = (√n)⁻¹ * ∑_{i < ⌈n t⌉₊} a i * unitClamp (n t - i)`. Wiener measure: `exists_wiener`, `isBrownianReal_wB : IsBrownianReal wB wMeasure` (`Brownian/Wiener.lean:268,298`).

## 5. Verdicts per paper item

Legend: REUSE (exact name), ADAPT (template, change), BUILD (estimate). "Lines" = new Lean lines.

### Appendix A (paper.txt:L5223-5733)

| Item | Verdict | Detail |
|---|---|---|
| Def (A.1) Q, eps | BUILD ~40 | define Q z := ∑' k : ℤ, q k * exp(I z k) for pmf q; or as `complexMGF`-based (Q z = `complexMGF X μ (I * z)`, `complexMGF_mul_I`) |
| **A.1** abs+unif convergence on S_ξ; Q holomorphic on open strip, continuous on closed | ADAPT ~150-250 | holomorphy on the open strip: REUSE `analyticOnNhd_complexMGF` (ML Probability/Moments/ComplexMGF.lean:185) via z ↦ I z with `integrableExpSet` ⊇ (−ξ0,0]; or Weierstrass `TendstoLocallyUniformlyOn.differentiableOn` + `tendstoUniformlyOn_tsum` (M-test). Closed-strip continuity: `continuous_of_dominated`/`continuousOn_tsum`. Template: DLQG1 `PGFFirstMoment.differentiableOn_tsum_weighted_geom_sum` (disk version) |
| **A.2** |Q(t)-1| ≤ C'|t|^α from tail ≤ C n^-α, X ≥ -1 | BUILD ~150-250 | summation by parts + `norm_exp_I_mul_ofReal_sub_one_le`; template UST `HeavyTail/TailExpansion.norm_cexp_sub_one_le_abs`, DLQG1 `PowerTailBounds.truncated_first_moment_power_tail_bound` for the truncated moment bound |
| **A.3** lattice span, {ε=0} ⊆ (2π/d)ℤ | BUILD ~120-250 (or ~60 for the weak form "ε(t) ≠ 0 for 0<|t|<2π/(b−a)") | triangle-equality via `sameRay_iff_norm_add` (strict convexity), `Finset.gcd` / `Int` subgroup = `Submodule.IsPrincipal`; the only use in §5/§6 is "eps ≠ 0 near 0" (weak form suffices; ask author whether the gcd statement is frozen) |
| **A.4** Re ε(t) ≥ 0 | BUILD ~30 | Re(1−Q(t)) = ∑ q(k)(1−cos kt), `Real.cos_le_one`, `tsum_nonneg` |
| **A.5** Re ε(z) > 0, Im z>0, X ≥ 0, q(0)<1 | BUILD ~60 | strict triangle inequality on the tail |
| **A.6** Re ε ≥ 0, Im ε ≥ 0 on (0,π), mean zero, X ≥ -1 | BUILD ~120-180 | induction `sin(k t) ≤ k sin t` (not in Mathlib; ~30 lines); needs `q(-1)=∑ k q(k)` from `E X = 0` (summability) |
| **A.7** |ε(z)| ≥ c|z|² near 0, X ≥ 0 | BUILD ~150-250 | Re ε(z) ≥ q(m)(1−e^{-my}cos mx); elementary real analysis |
| **A.8** local holomorphic log L_ε, Im bounded, 2log|z|−C ≤ Re L_ε ≤ log|z|+C | BUILD ~500-900 | steps: K_n positivity (use `Complex.norm_le_of_forall_mem_frontier_norm_le` on exp(−K_n) instead of a harmonic minimum principle, or the Fejér identity + `HarmonicOnNhd`/mean value); A,B holomorphic series (`differentiableOn_tsum...`, `hasSum`), factorization 1−ψ(u) = −((1−u)²/u)M(u), then **all logs can be principal logs**: Re M ≥ c>0 and Re φ>0 near 0, so L_ε = 2 Log z + Log φ + Log M(e^{iz}) with `Complex.log`, `ContinuousOn.clog`, `DifferentiableAt.clog`, `log_re`, `log_im`, `arg_*` -- no `[Sch14, Prop 1.21]` needed. Mathlib-only. Template: none (DLQG1/UST never do this) |

### Section 5 (LDP) (paper.txt:L2374-3536)

| Item | Verdict | Detail |
|---|---|---|
| **5.1** Taylor expansion/DCT for E[(1−ε)^R(1−δ)^{−L}] = 1 ⇒ (5.5) | BUILD ~300-500 | two-variable Taylor with remainder bounds (5.6)-(5.7), `min{1,x} ≤ x^η`, DCT (`tendsto_integral_of_dominated_convergence`) with 2+η moment. Template: UST `Internal/Thm18/Expansion.lean` (`taylorRem_bound`, `genFun_taylor_bound`) for 1-D; paper-specific 2-D algebra is new |
| **5.2** ε/δ → λ ∈ {λ±}, rates | BUILD ~300-500 | bounded ⇒ subsequence limit ⇒ quadratic roots; connectedness of ζ((0,r')) in U+ ∪ U− (Mathlib `IsPreconnected.image`, `isPreconnected_iff_subset_of_disjoint`); `arg` is C¹ near non-real λ (`Complex.continuousAt_arg`, `ContDiffAt` of arg off slit) |
| (5.3)/Lemma 5.3 \|ε(t)\| ≤ C√\|t\| | out of scope here (needs A.2 + combinatorics); persistence tail: bipolar-busemann `Walk/Fluct/Persistence.lean:515 real_measure_lt_negTime_le` | |
| **5.4** |V1|, |U2| ≤ C(|ε|+|δ|)^η | BUILD ~200-350 | arg arithmetic mod 2π, `Complex.arg_mul`-type facts, A.4/A.5 sign info, 5.2 |
| **5.7** Poisson/boundary/gradient for harmonic S on half-disk | **BUILD ~1500-2500 (largest analytic piece)** | pieces: (a) Poisson integral on ℝ of bounded continuous data: define, show harmonic (differentiation under the integral, `HarmonicAt`; could transport the disk Poisson kernel by Cayley map), boundary continuity (approximate identity; DLQG1 `Tauberian/PoissonBoundary.lean` + Mathlib `poissonKernel` are disk templates only); (b) Schwarz reflection for harmonic functions continuous to the boundary and vanishing on it (not in Mathlib); (c) removable singularity of harmonic R with R = o(|z|^{-1}) -- replace [ABR01 Thm 9.17] Laurent expansion by: F := ∂_x R − i ∂_y R is holomorphic on the punctured disk (`HarmonicAt.differentiableAt_complex_partial`, `analyticAt_complex_partial`), Cauchy estimates (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) give F = o(|z|^{-2}), `differentiableOn_update_limUnder_of_isLittleO` etc. then odd symmetry kills the residue and R extends (needs a harmonic primitive on the disk: `HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`); (d) gradient bound via Cauchy estimate; (e) ∇H(iy) bound: differentiate under integral, scaling t = ys, `integrableOn_Ioi_rpow...`/Beta integral ∫ s^ξ/(1+s²) (Mathlib `integral_rpow_div_one_add_sq`? not present; use Gamma/Beta: `Real.Gamma`, `betaIntegral`). Assumption (iv) variant adds (d)+(e) |
| **5.5** (V1 continuity + |∇V1(iy)| ≤ C y^{η/2−1}) | BUILD ~100-150 given 5.7 | verify (i)-(iv); A.5 for boundedness of arg |
| **5.6** (U2 continuity) | BUILD ~100-150 given 5.7 | uses A.7 for U2 = o(|z|^{-1}) |
| **5.8** lim U1(iy) = c1, lim U2(iy) = 0 | BUILD ~200-300 (shared with 6.10) | generic lemma "T holomorphic on D◦, |∇Im T(iy)| ≤ C y^{κ−1}, κ>0 ⇒ Re T(iy) converges as y↓0": CR gradient equality `‖fderiv ℝ (re ∘ T)‖ = ‖deriv T‖ = ‖fderiv ℝ (im ∘ T)‖` (from `Complex.reCLM`, `HasDerivAt.hasFDerivAt`; not stated in Mathlib), FTC `intervalIntegral.integral_eq_sub_of_hasDerivAt`, Cauchy criterion `cauchySeq_tendsto_of_complete` / `Filter.Tendsto` of Cauchy function |
| Prop 2.1 assembly (exponentiate, branch θ<0 excluded) | BUILD ~250-400 | (not in the requested list; Props 2.1/2.3 are anchors) |
| **5.9** Laplace Tauberian: E e^{−yZ} = 1 − C y^ν + o(y^ν) ⇒ P(Z>k) ~ C k^{-ν}/Γ(1−ν) | ADAPT ~250-400 | for ℕ-valued Z (Z = −(X(1)−X(0)) ≥ 1 in LDP). Chain: y ~ r = 1−e^{−y}; `Tauberian.tendsto_tail_laplace_of_pgf_defect` → `tendsto_partial_sum_range_of_laplace_power_limit` → `tendsto_density_of_antitone_partial_sum_power` → `tendsto_power_limit_of_succ` (copy of `TauberianPower.tendsto_tail_power_of_boundary_expansion` lines 55-87 with Laplace hypothesis) → `probability_real_tail_isLittleO_of_fiber_tail`. Requires import of `Tauberian.TauberianPower` (31 mods / 4202 lines) or copy of the four lemmas (Apache-2.0 header, ~600 lines of dependencies). Note: DLQG1's `tauberian`/`real_tauberian_below_one` have the *characteristic-function* hypothesis and do **not** apply directly (our input is the imaginary-axis Laplace asymptotics) |
| §5.4 tail steps (5.42)-(5.46) compound-sum tails | BUILD ~300-500 | `Probability.heavyTail_maximal_lt_one` (HeavyTailNoCenter, 3 mods) gives the (5.46) uniform bound P(S_a>k) ≤ C a k^{-α}; (5.42) union/Bonferroni argument is new; dominated convergence over (A,B) |

### Section 6 (SDP) (paper.txt:L3537-4569)

| Item | Verdict | Detail |
|---|---|---|
| **6.1**, **6.2** (SDP analogues of 5.1, 5.2) | ADAPT ~150-300 each | same proofs; make 5.1/5.2 generic over the support constraint (R ≥ 0, −L ≥ 0 vs R ≥ −1) |
| **6.3** (zero means) | BUILD ~300-500 | `charFun` expansion with finite mean (`iteratedDeriv_charFun_zero`, ML TaylorExpansion.lean:109, or `contDiff_charFun`); the a.s. non-divergence of X(k) comes from [BGW26a] coalescence + `ProbabilityTheory.strong_law_ae` (positive-part infinite-mean version is separate) |
| **6.4** remark (arg ranges ⇒ λ = λ+) | BUILD ~100 | uses A.6 |
| §6.2 abstract logs L_ε, L_δ, L_ζp, L_ζr | via A.8 | definitions ~50 |
| **6.5** (L_ζp extends continuously to the real axis; Im L_ζp(t) = θ+2πn+o(.)) | BUILD ~400-700 | sector argument: `Complex.log` on S+ ⊂ slitPlane (`ContinuousOn.clog`, `exp_eq_one_iff`), L−Log ∈ 2πiℤ is constant on a connected set (`IsPreconnected.constant`-type for continuous maps into a discrete set; Mathlib `IsPreconnected.eq_of_sq_eq`-style lemmas / `ContinuousOn` into `ℤ` via `Int`-valued continuous map `isPreconnected.constant`), independence of the integer from s. Mathlib's `Complex.exists_continuousOn_eqOn_exp_comp` handles only open simply connected sets (apply to the open half-disk for a continuous log; boundary extension still manual) |
| **6.6** (Re L_ζr extends continuously) | BUILD ~80-120 | log|ζ_r| continuous |
| **6.7** (|V1|,|U2| ≤ C(|ε|+|δ|)^η, ≤ C|t|^η) | BUILD ~100-150 | `|1−e^{ix}| ≤ |x|` (`Real.norm_exp_I_mul_ofReal_sub_one_le`) |
| **6.8**, **6.9** | BUILD ~100-150 each | from 5.7 (+ A.8 boundedness / log growth) |
| **6.10** | ADAPT ~50-100 | same generic lemma as 5.8 |
| Prop 2.3 assembly incl. exponent admissibility, Fatou for 2nd moment | BUILD ~400-600 | not in requested list |
| **6.11** Laplace Tauberian above one: E e^{−yX} = 1 − μ1 y + C y^{1+ν} + o ⇒ P(X>R) ~ Cν/Γ(1−ν) R^{−1−ν} | ADAPT ~300-500 | template: DLQG1 `PaperProofs.AppendixA.tauberian_above_one` (`TauberianAboveOne.lean`) proof: first moment (`HigherOrderBoundary`), normalized tails g_k = tail_k/μ1 (`TailGeneratingFunction.normalized_tail_coefficients`), then ν-Tauberian for g and tail transfer (`IntegratedTailTransfer`). Replace the circle-boundary hypotheses by the Laplace ones (the pgf radial quantity (1−ψ(1−r))/r^{ν} is already a Laplace-type object, so the second half transfers unchanged). Generic ℕ-valued form suffices (X+1 ∈ ℕ) |
| **6.12** tail bound for sums, α∈(1,2), Z ≥ −1, E Z = 0, P(Z>t) ≤ C0 t^{−α} | REUSE+wrapper ~80-150 | from `Probability.heavyTail_maximal` (HeavyTailMaximal.lean:576, 1 mod): P(|Z|>x)=P(Z>x) for x ≥ 1 (since Z ≥ −1), take A = t/m^{1/α} ≥ 1 giving C' m t^{−α}; case t < m^{1/α} trivial (C ≥ 1). Mathlib-only closure. (The paper's proof via Bennett/mgf is not needed) |

### Theorem 1.6 FCLT and §8 Donsker

| Item | Verdict | Detail |
|---|---|---|
| tail → charFun expansion, two-sided: P(Z>x)~c+ x^-α, P(Z<−x)~c− x^-α ⇒ char. fn. 1 − κ_±|t|^α (+ i c1 t when α>1, mean 0) | BUILD ~600-1000 | UST `HeavyTail/TailExpansion.lean` (498) + `ImproperIntegral.lean` (244) are the 3/2 one-sided templates; replace with Gamma-function constants (`Real.Gamma`, `Gamma_mul_Gamma_one_sub`) |
| scalar/fdd CLT with skew | REUSE | DLQG1 `tendsto_charFun_skewStable_pow` / `_sum` / `tendsto_skewStable_processVector_law` (general ν, κp, κm) |
| tightness of window path laws (J1) | REUSE | DLQG1 `scaledPartialSumWindow_isTight_lt_one'` (ν<1, no centering) and `_gt_one` (1<ν<2, mean 0); hypothesis `hTail` from `exists_powerTailBound` (REUSE) |
| half-line window limit, fdd structure, existence of limit, stochastic continuity, no fixed jumps | ADAPT ~1500-2500 | template UST `HeavyTail/{WindowTight,WindowLimit,HalfPathWindow,JumpMass,JumpClosed,PartitionJumps,LevyFields,MeanZero,UnifIntegrable,TailBounds}` (about 3300 lines, all 3/2-specific); generalize exponent, constants (κ+, κ−) and replace spectrally-positive facts by the three cases (subordinator α<1; spectrally positive α∈(1,2); two-sided skewed) |
| gluing of two independent halves, Slutsky for the floor path, left-limit reversal, local J1 whole-line topology | REUSE/ADAPT ~300-500 | DLQG1 `wholeLineGlueZero`, `tendsto_probabilityProduct_map_wholeLineGlueZero`, `continuous_wholeLineGlueZero`; UST `HeavyTail/{Glue,Slutsky,Decomposition}` (exponent-free except scaling exponent 2/3) |
| identification of the limit law as stable (partition char. function) | ADAPT ~300-500 | DLQG1 `StablePartitionLaw`/`StrictStableLaws` for the symmetric/specific cases; UST `StablePartitionChar`, `LevyFields`; need a general `IsStableLevyLaw α κ+ κ−` predicate (author-frozen statement choice) |
| subordinator characterization (−X on [0,∞) is a d_L/2-stable subordinator): monotone paths | BUILD ~300-500 | DLQG1 `StableProcessPathSupport.ldpStableHalfLaw_ae_antitone` is exponent-2/3-hard-wired (the file's closure is 1226 modules!) -- rewrite generically via closed set of antitone paths + `cadlagLocal_antitone_of_dense` (copy) |
| **Thm 1.6 total** | BUILD/ADAPT ~4000-7000 | largest block of the project |
| **§8 Donsker** (D_n/√n → σ sup(B−inf B)) | ADAPT ~200-400 | REUSE `Donsker.tendstoInDistribution_polyWalk` (Y ≡ 0, Z = (σ·wB, 0); `exists_wiener`/`isBrownianReal_wB`); NEW: continuity of `Φ(f) = sup_{t∈[0,1]}(f t − inf_{s∈[0,t]} f s)` on `C(ℝ≥0, ℝ)` in compact-open topology (Lipschitz in the sup norm on [0,1]), equality of Φ on polyWalk with the integer-time max (piecewise linear ⇒ knots), `TendstoInDistribution.continuous_comp` (ML) |

## 6. Ranked gaps (largest first)

1. **Thm 1.6 heavy-tailed FCLT in the local J1 topology, general α and skewness** (~4000-7000 lines): the generic ingredients are in DLQG1 (skewed-stable fdd, window tightness for both α regimes, gluing) and UST (3/2 assembly), but the assembly for α∈(1/2,1) subordinator, α∈(1,3/2) spectrally positive, and the two-sided skewed left half does not exist. Dominant risk: dependency weight (DLQG1 Probability closures of 38-66 modules / 12-20k lines) and the J1/Prokhorov window-limit argument.
2. **Prop 5.7 (half-disk Poisson/reflection/removable-singularity/gradient)** (~1500-2500): no Mathlib support beyond the disk Poisson formula, harmonic API, Cauchy estimates, removable singularities; used by Props 5.5, 5.6, 6.8, 6.9 (and indirectly 2.1, 2.3).
3. **Lemma A.8 plus Lemmas 6.5/6.6 (abstract logarithms)** (~1000-1700 total): elementary but long; all-principal-log trick shortens A.8; Mathlib's `exists_continuousOn_eqOn_exp_comp` helps only partly.
4. **Laplace-form Tauberians 5.9 and 6.11** (~550-900): chain exists in DLQG1 in characteristic-function form; must be re-hung on Laplace hypotheses (6.11 more work than 5.9); import weight 31-38 DLQG1 Tauberian modules unless copied.
5. **Lemma 5.1/6.1 (2-D Taylor + DCT), Prop 5.2/6.2 (roots, connectedness), Lemma 5.4/6.7** (~1000-1600): new but standard.
6. **Lemmas 5.8/6.10 + Prop 2.1/2.3 assembly** (~900-1500): CR gradient lemma, FTC, Cauchy limit; exponent admissibility (6.2 end) and Fatou argument.
7. **Appendix A.1-A.7** (~900-1500 total): all new, all elementary.
8. **§8 Donsker** (~200-400): mostly assembly on vendored Donsker.
9. Lemma 6.12 (REUSE+~100), Lemma 6.3 (~300-500).

## 7. Questions / risks for the author

- Appendix A: please confirm A.3 is frozen with the gcd d (a weaker "ε(t)≠0 for 0<|t|<2π/(b−a)" suffices for all uses in §5-6).
- Thm 1.6 convention for negative times (X(−t) as stated vs left-limit reversal `wholeLineGlueZero`): DLQG1 formalizes the reversal; the paper statement is silent (DLQG1 CORRESPONDENCE.md:22 flags this).
- Thm 1.6 statement shape: the paper says "−X|[0,∞) is a d_L/2-stable subordinator" etc. with skewness −sk. We need a generic frozen predicate for strictly stable Lévy laws with given (α, κ+, κ−) or (α, skewness, scale); DLQG1's `StablePartitionLaw` (exponent function Ψ) is the cleanest available shape.
- Import policy: every useful DLQG1 module (Tauberian chain 31-48 mods; Probability FCLT ingredients 25-66 mods) exceeds the "at most 10" rule used for bipolar-busemann. Needs an orchestrator decision: import `TauberianPower` (31 mods/4.2k lines), `ScaledWindowModulusGtOne` (34 mods/12.3k), `WholeLineGlueLaw` (45 mods/13.6k), `HeavyTailMaximal` (1 mod/743, trivial).
- UST vendoring requires stripping `DirectedUST.Frozen.*` dependencies (Step, walkLaw) from `HeavyTail/Basic.lean` and `TwoSided.lean`.
