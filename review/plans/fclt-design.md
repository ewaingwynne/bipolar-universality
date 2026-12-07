# Design spike D-C: Theorem 1.6 (heavy-tailed FCLT in the local Skorokhod topology on ℝ)

Status: design only (2026-12-07). Author: design-spike worker (brief `briefs/D-C-fclt-design.md`). No production Lean
code was written; the Lean text below was elaborated in `.lake/probes/fclt/` (with `sorry`, deleted at the end) and
copied here verbatim. Numerics: `tools/ref/fclt_levy.py` (`python3 -I tools/ref/fclt_levy.py selftest`, all groups pass).

Locators: `paper.txt:Lx` (transcript; formulas re-checked against `source/universality.pdf` pp. 8-9). DLQG1 = `.lake/packages/DirectedDistances`
(= `~/ext-src/dlqg1`, commit 5c4602b). UST = `~/directed-distance-ust`.

## 0. Decisions at a glance

1. **Statement shape (default).** `thm_1_6_ldp` / `thm_1_6_sdp` over `(W : Weights) (X) (hX : Measurable X) (hB : a.s. Busemann along {x_k})`
   (the shape of the sealed `thm_1_7_*`), conclusion
   `∃ cR cL μR μL, IsNegStableSubordinatorLaw (d_L/2) cR μR ∧ IsStrictStableLaw (d_L/2) cL (-sk_L) μL ∧ TendstoInDistribution (k ↦ k^{-2/d_L} X(⌊k·⌋)) atTop wholeLineGlueZero (μR ⊗ μL)`.
   Space: DLQG1's `WholeLineCadlag` (Billingsley weighted local-J1 metric on D(ℝ)); halves on `CadlagLocalZero`; glue = `wholeLineGlueZero`
   (right-continuous reversal, DLQG1 ruling). SDP: `IsSpectrallyPositiveStableLaw (d_S/2)` and `-sk_S`.
2. **Stable-law predicate (default).** `IsStrictStableLaw α c β μ`: `0<α<2, α≠1, 0<c, |β|≤1` and the partition characteristic function
   `∏ exp(-Δt Ψ(u_j))` with `Ψ(u) = c|u|^α (1 - i β tan(πα/2) sign u)` (Samorodnitsky-Taqqu form = the paper's footnote-8 skewness; verified, §1.3).
   Subordinator = `β = -1, α<1`; spectrally positive = `β = 1, α>1`. DLQG1's `LdpStableHalfLaw a`/`SdpStableHalfLaw b` are the cases
   `(α,c,β) = (2/3,a/2,-1)` and `(4/3,b/2,1)`; its symmetric predicate is `β=0`.
3. **Route.** Pre-limit: Prop 1.7 (i)-(iii) gives independent increments, iid on each half, one-sided bound; Thm 1.9 gives the tail constants
   `(c_L; c_L^±)` / `(c_S; c_S^±)`. Build a *generic* half-line stable FCLT for iid sequences with two-sided regularly varying tails
   (exponent `α∈(0,1)∪(1,2)`, mean zero if `α>1`), glue two independent halves, then specialise. The generic half-line theorem is a
   port of the UST `HeavyTail` library from `α=3/2` to general `α` and from a spectrally positive tail to two-sided tails.
4. **New mathematics** (not in DLQG1/UST/Mathlib): (a) tail asymptotics ⇒ characteristic-function expansion `1 - κ_±|t|^α + o(|t|^α)`
   for every `α∈(0,1)∪(1,2)`, two-sided (`StableFCLT.Tail`, ≈ 1,600 lines); (b) the Gamma-function phase
   `∫₀^∞ (e^{iy}-1-iy1_{α>1}) y^{-α-1}dy = -Γ(1-α)/α · e^{-iπα/2}` to identify `κ` with the Samorodnitsky-Taqqu `c, β` (≈ 600 lines;
   Mathlib has no oscillatory Gamma integral); (c) `ρ∈(-1,0)` and `γ` from `ρ` (≈ 400 lines); (d) assembly (≈ 1,000 lines).
5. **Reuse.** DLQG1 generic `Probability.*` modules, 63 modules / 19,294 lines in total, *all* already built, zero triangulation-specific
   (§3.2); skewed-stable fdd, window tightness in both regimes, truncated-moment bounds and `integrable` from power tails, whole-line glue,
   local-law criterion are used as imports. UST: vendor ≈ 1,900 lines unchanged (exponent-free: windows, cutoffs, projective realization,
   glue, Slutsky) and port ≈ 1,900 lines (exponent `3/2 → α`, `κ` parametrised); skip ≈ 2,200 lines (jump/mean-zero/UI/`IsStrictStableUpwardLevyLaw`
   machinery is *not needed* because our predicate is a partition characteristic function).
6. **Size.** Core ≈ 8,550 lines in 9 packets (`P0`-`P8`), optional ≈ 2,000 (non-vacuity lemma, literal real `k`, path-level conjuncts).
   Fable candidates: `P2` (Abelian lemma) and `P5` (Gamma phase) only after a failed Sonnet attempt; `P10` (real `k`).
7. **Author rulings needed** (§7): negative-time convention (queued), stable predicate form, scale quantifier, `k∈ℕ` vs real `k`,
   confirmation of the local-J1 space; everything else is AUTO-eligible.


## 1. What the paper states, and the conventions fixed by the audit

### 1.1 The statement (paper.txt:L408-424, PDF p. 8; proof L516-523, PDF p. 9)

For `γ∈(0,√2)` with `ρ = -cos(γ²π/4)` ((1.9)-(1.10)): `d_L = 2-γ²/2`, `d_S = 2+γ²/2`, `sk_L = (1+2ρ)/(1-2ρ)`, `sk_S = -(1+2ρ)/(1-2ρ)` (1.13).
Hence `α_L := d_L/2 ∈ (1/2,1)`, `α_S := d_S/2 ∈ (1,3/2)`, and the normalisation `k^{-2/d} = k^{-1/α}`.
In the local Skorokhod topology on ℝ (all stable processes strictly stable):

* **LDP:** `{k^{-2/d_L} X(⌊kt⌋)}_{t∈ℝ} ⇒ X` with `-X|[0,∞)` a `d_L/2`-stable subordinator; `X(-·)|[0,∞)` a `d_L/2`-stable Lévy process with
  skewness `-sk_L`, independent of `X|[0,∞)`.
* **SDP:** `X|[0,∞)` a `d_S/2`-stable Lévy process with only upward jumps; `X(-·)|[0,∞)` `d_S/2`-stable with skewness `-sk_S`, independent.

Footnote 8 (paper.txt:L449-452): skewness `β∈(-1,1)` of a Lévy process is defined by `E N_u^+(t) / (E N_u^+(t)+E N_u^-(t)) = (1+β)/2`
(`N_u^±` = number of jumps `> u` resp. `< -u` up to `t`). The proof (L516-523) says: immediate from Prop 1.7, Thm 1.9 and the heavy-tailed FCLT
[Whi02, Thm 4.5.1-4.5.3], with `sk_* = (c_*^+ - c_*^-)/(c_*^+ + c_*^-)`.

Inputs (all about `ξ_k := X(k)-X(k-1)`): Prop 1.7 (sealed Busemann `thm_1_7_i..iv`): (i) `{ξ_k}_{k∈ℤ}` independent; (ii) `ξ_k ~ ξ_1` for `k≥1`,
`ξ_k ~ ξ_0` for `k≤0`; (iii) `ξ_k ≤ -1` (LDP) resp. `ξ_k ≥ -1` (SDP) for `k≥1`. Thm 1.9: (va) `P(ξ_1<-k)=c_L k^{-α_L}+o`, `P(ξ_0>k)=c_L^+ k^{-α_L}+o`,
`P(ξ_0<-k)=c_L^- k^{-α_L}+o` with `c_L^+ = c_Lσ_Lσ_R/(2ν(1,-1))`, `c_L^- = -ρc_Lσ_Lσ_R/ν(1,-1)`; (vb) the SDP analogue with
`P(ξ_1>k)=c_S k^{-α_S}+o`, `c_S^+ = -ρc_Sσ_Lσ_R/ν(1,-1)`, `c_S^- = c_Sσ_Lσ_R/(2ν(1,-1))`, and `E ξ_0 = E ξ_1 = 0`.

### 1.2 The three conventions the Lean statement has to fix

**(a) Negative times.** For a càdlàg limit `X`, `t↦X(-t)` is càglàd, so "`X(-·)|[0,∞)` is a Lévy process" is only meaningful up to the modification at the
(a.s. no) fixed jumps. DLQG1 ruling (CORRESPONDENCE.md Thm 1.6 row; `wholeLineGlue`/`leftLimitReversal`, `SkorokhodJ1WholeLineGlue.lean`): the half law
`μL` on `CadlagLocalZero` is the law of the *right-continuous* process `Z(s) = X((-s)-)`, and the whole-line path is
`wholeLineGlueZero (x,y)(t) = x(t)` for `t≥0`, `= y.leftLim(-t)` for `t<0`. A Lévy process has no fixed discontinuities, so for every fixed `s`, `X(-s) = Z(s)`
a.s.; hence "`X(-·)|[0,∞)` has the finite-dimensional laws of the Lévy process `Z`" is literally true and the convention loses nothing. (Queued in
`next-packet-pending.md`; default accepted here.)

**(b) Skewness sign for the reversed half.** If `P(ξ_0>k)~c^+k^{-α}`, `P(ξ_0<-k)~c^-k^{-α}`, the reversed process `Z(s)=X(-s)` has increments `-ξ`,
so its up-jumps are the down-jumps of `ξ`: `β(Z) = (c^- - c^+)/(c^+ + c^-) = -sk`, matching the paper's "skewness `-sk`". Checked numerically for
`γ∈{0.2,0.7,1.0,1.3,1.41}` (`fclt_levy.py skew`; `β_left = -sk_L ∈ (-1, 1/3)`, in particular `|β|<1`).

**(c) Floor path versus glued path.** With `ζ^R_j = ξ_{j+1}`, `ζ^L_j = -ξ_{-(j+1)}` (`j≥0`) and `K=k+1`, the half paths
`P^R_k(s)=K^{-1/α}∑_{j<⌊Ks⌋}ζ^R_j`, `P^L_k` give `wholeLineGlueZero(P^R_k,P^L_k)(t) = K^{-1/α}X(⌊Kt⌋)` for `t≥0` and
`K^{-1/α}(X(⌊Kt⌋)+ξ_0)` for `t<0` (the constant `K^{-1/α}ξ_0`, checked on 161 sample times by `fclt_levy.py glue`; UST `dist_scalingPathR_glue_le`
proves `dist ≤ K^{-1/α}|ξ_0|`). A Slutsky step (UST `Slutsky.lean`, 96 lines, Mathlib-only) removes it. The two half sequences are independent
(UST `indepFun_halfPathZero_halves`, for the family `{ξ_k}_{k∈ℤ}` of Prop 1.7(i)).

### 1.3 The exponent with the paper's skewness (derivation, verified numerically)

Let `g_α(y) = e^{iy} - 1 - iy·1_{α>1}` and `J(α) = ∫₀^∞ g_α(y) y^{-α-1} dy` (absolutely convergent for `α∈(0,1)∪(1,2)`). For a Lévy measure
`α C^+ x^{-α-1}dx` on `(0,∞)` and `α C^- |x|^{-α-1}dx` on `(-∞,0)` (so `N^±` intensities `∝ C^±`, footnote 8 gives `β=(C^+-C^-)/(C^++C^-)`), the Lévy-Khintchine
exponent for `u>0` is `Ψ(u) = κ u^α`, `κ = -α(C^+ J + C^- \bar J)`, and `Ψ(-u)=\bar{Ψ(u)}`. The Gamma evaluation
`J(α) = -Γ(1-α)/α · e^{-iπα/2}` (verified to 1e-6 for six values of `α`, `fclt_levy.py gamma_phase`) gives
`κ = Γ(1-α)(C^+ e^{-iπα/2} + C^- e^{iπα/2}) = c(1 - iβ tan(πα/2))`, `c = Γ(1-α)cos(πα/2)(C^++C^-) > 0` (since `Γ(1-α)cos(πα/2)>0` on both ranges),
`β = (C^+-C^-)/(C^++C^-)`. Thus `Ψ(u) = c|u|^α(1 - iβ tan(πα/2) sign u)` is the Samorodnitsky-Taqqu strictly stable exponent, and the paper's skewness
convention coincides with it. Sanity cases (`fclt_levy.py kappa`): `C^+=0` (LDP right half: negative subordinator) gives `β=-1`, `Ψ = c|u|^α(1+i tan(πα/2) sign u)`;
`C^-=0` with `α>1` (SDP right half) gives `β=1`. For `α=2/3` and `4/3` this reproduces DLQG1's `LdpStableHalfLaw`/`SdpStableHalfLaw` (`1+i√3 sign u`, `c=a/2`).
A direct check against an explicit lattice law with exact power tails (`fclt_levy.py charfun`: six `(α,C^+,C^-)` including `α=1.3,1.45` with mean zero) confirms
`E e^{itZ} = 1 - κ t^α + o(t^α)` (Aitken-extrapolated relative error `< 0.7%`).

Triangulation sanity: `ω_{1,2}=ω_{2,1}=1` gives `ρ=-1/2`, `γ²=4/3`, `d_L=4/3`, `d_S=8/3`, `sk_L=sk_S=0` (symmetric left halves), exponents `(2/3,4/3)`, exactly DLQG1's Thm 1.6.


## 2. Exact statement candidates

All Lean below elaborated with `lake env lean .lake/probes/fclt/Stmt1.lean` / `Stmt3.lean` (only `sorry` warnings), against the pinned
Mathlib, `bipolarbusemann` and DLQG1. Placement when frozen: one public declaration per file under `Frozen/Defs/` (definitions, docstring = paper
locator) and `Frozen/Anchors/` (the two theorems, prefix/proof/suffix in the sealed-anchor style).

### 2.1 Default candidate C1 (`Stmt1.lean`, verbatim)

```lean
module

public import Mathlib
public import DirectedDistances.Probability.WholeLineGlueLaw
public import DirectedDistances.Probability.SkorokhodFloorStep
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instIsProbabilityMeasureNu
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Diffusive.Weights_rho

/-! Probe: Theorem 1.6 statement candidates. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology
open DirectedDistances.Probability BipolarBusemann

namespace BipolarUniversality

/-- `ρ(γ) = -cos(γ² π / 4)`, (1.10). -/
def rhoOfGamma (γ : ℝ) : ℝ := -Real.cos (γ ^ 2 * Real.pi / 4)

/-- `d_L(γ) = 2 - γ²/2`, (1.13). -/
def dL (γ : ℝ) : ℝ := 2 - γ ^ 2 / 2

/-- `d_S(γ) = 2 + γ²/2`, (1.13). -/
def dS (γ : ℝ) : ℝ := 2 + γ ^ 2 / 2

/-- `sk_L(γ) = (1 + 2ρ)/(1 - 2ρ)`, (1.13). -/
def skL (γ : ℝ) : ℝ := (1 + 2 * rhoOfGamma γ) / (1 - 2 * rhoOfGamma γ)

/-- `sk_S(γ) = -(1 + 2ρ)/(1 - 2ρ)`, (1.13). -/
def skS (γ : ℝ) : ℝ := -((1 + 2 * rhoOfGamma γ) / (1 - 2 * rhoOfGamma γ))

/-- The parameter `γ ∈ (0, √2)` of (1.10): `ρ = -cos(γ² π / 4)`. -/
def gammaOf (W : Weights) : ℝ := Real.sqrt (4 / Real.pi * Real.arccos (-W.rho))

instance instIsProbabilityMeasureLawZ (W : Weights) : IsProbabilityMeasure W.lawZ := by
  unfold Weights.lawZ; infer_instance

/-- The characteristic exponent of a strictly `α`-stable Lévy process (`α ≠ 1`), in the paper's
skewness convention (footnote 8; the standard Samorodnitsky–Taqqu parametrisation):
`Ψ(u) = c |u|^α (1 - i β tan(π α / 2) sign u)`. -/
def stableExponent (α c β : ℝ) (u : ℝ) : ℂ :=
  (c : ℂ) * ((|u| ^ α : ℝ) : ℂ) *
    (1 - Complex.I * (β : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ) *
      ((if 0 < u then (1 : ℝ) else if u < 0 then -1 else 0 : ℝ) : ℂ))

/-- `μ` is the law on càdlàg paths started at 0 of a Lévy process whose increment over a time interval
of length `h` has characteristic function `exp (-h Ψ(u))` (finite-dimensional distributions
over every partition; copy of DLQG1 `StablePartitionLaw`). -/
def LevyPartitionLaw (Ψ : ℝ → ℂ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  ∀ (k : ℕ) (t : Fin (k + 1) → Set.Ici (0 : ℝ)),
    (t 0 : ℝ) = 0 → Monotone t → ∀ u : Fin k → ℝ,
    (∫ x : CadlagLocalZero, Complex.exp
      (((∑ j : Fin k, u j * (x.1.1 (t j.succ) - x.1.1 (t j.castSucc)) : ℝ) : ℂ) * Complex.I)
        ∂(μ : Measure CadlagLocalZero)) =
      ∏ j : Fin k, Complex.exp
        (-((((t j.succ : ℝ) - (t j.castSucc : ℝ) : ℝ) : ℂ) * Ψ (u j)))

def IsStrictStableLaw (α c β : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  0 < α ∧ α < 2 ∧ α ≠ 1 ∧ 0 < c ∧ -1 ≤ β ∧ β ≤ 1 ∧ LevyPartitionLaw (stableExponent α c β) μ

def IsNegStableSubordinatorLaw (α c : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  α < 1 ∧ IsStrictStableLaw α c (-1) μ

def IsSpectrallyPositiveStableLaw (α c : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  1 < α ∧ IsStrictStableLaw α c 1 μ

/-- The rescaled floor path `t ↦ k^{-2/d} X(⌊k t⌋)` (`k` replaced by `k + 1`). -/
def busemannScalingPath (d : ℝ) (X : ℤ → ℤ) (k : ℕ) : WholeLineCadlag :=
  ⟨fun t => (((k + 1 : ℕ) : ℝ)) ^ (-(2 / d)) * (X ⌊((k + 1 : ℕ) : ℝ) * t⌋ : ℝ),
    floorStep_isCadlag (fun j => (X j : ℝ)) _ ((k + 1 : ℕ) : ℝ) (by positivity)⟩

theorem thm_1_6_ldp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ (cR cL : ℝ) (μR μL : ProbabilityMeasure CadlagLocalZero),
      IsNegStableSubordinatorLaw (dL (gammaOf W) / 2) cR μR ∧
      IsStrictStableLaw (dL (gammaOf W) / 2) cL (-skL (gammaOf W)) μL ∧
      TendstoInDistribution
        (fun (k : ℕ) (ξ : ℤ → Step) => busemannScalingPath (dL (gammaOf W)) (X ξ) k) atTop
        wholeLineGlueZero (fun _ => W.lawZ)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) := by
  sorry

theorem thm_1_6_sdp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ (cR cL : ℝ) (μR μL : ProbabilityMeasure CadlagLocalZero),
      IsSpectrallyPositiveStableLaw (dS (gammaOf W) / 2) cR μR ∧
      IsStrictStableLaw (dS (gammaOf W) / 2) cL (-skS (gammaOf W)) μL ∧
      TendstoInDistribution
        (fun (k : ℕ) (ξ : ℤ → Step) => busemannScalingPath (dS (gammaOf W)) (X ξ) k) atTop
        wholeLineGlueZero (fun _ => W.lawZ)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) := by
  sorry

end BipolarUniversality
end
```

Notes on C1.

* **Hypotheses** `(W, X, hX, hB)` are exactly those of the sealed `thm_1_7_i..iv` (`hB` = a.s. `BusemannAlong xdp univ 0 (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (X ξ ·)`;
  `IsBusemann` contains `X(0)=0`). Thm 1.6 is stated for every measurable `X` that is a.s. the Busemann function (a.s. unique by Prop 1.5), the shape UST
  froze and that stays consistent with the re-export anchor for Prop 1.5.
* **Space and convergence.** `TendstoInDistribution` (Mathlib) with limit random element `wholeLineGlueZero` on `(CadlagLocalZero × CadlagLocalZero, μR ⊗ μL)`;
  its `forall_aemeasurable` field makes measurability of every scaled path part of the conclusion (no unproved `ProbabilityMeasure.map` instance in the statement).
  `WholeLineCadlag := {f : ℝ → ℝ // IsCadlag f}` carries DLQG1's metric `wholeLineLocalJ1Distance = ∑ 2^{-(m+1)} min(1, d_{J1}(cutoff_m f, cutoff_m g))`
  (Billingsley §16 weighted local J1 metric), a Polish space (`SkorokhodJ1WholeLineLocal`, `WholeLineGlueLaw`). This is what "the local Skorokhod topology on ℝ" is formalised as.
* **Scaling.** `busemannScalingPath d X k = (t ↦ (k+1)^{-2/d} X(⌊(k+1)t⌋))`, the `k↦k+1` shift of the already-frozen UST `scalingPath` (a positivity device; same
  family, same limit). The literal real-`k` statement is variant R (§2.2) and costs packet `P10`.
* **Parameters.** `gammaOf W = √((4/π) arccos(-ρ(W)))` is the inverse of (1.10) (`ρ = -cos(γ²π/4)`, `γ²π/4∈(0,π/2)`); `gammaOf_spec` (`P0`) proves `0<γ<√2` and
  `ρ(W) = rhoOfGamma γ`, which needs `ρ∈(-1,0)` (not yet proved in `bipolarbusemann`: only `rho_sq_le_one`, survey line 19). `dL, dS, skL, skS` are literal (1.13) as functions of `γ`
  (`skL γ = (1+2ρ(γ))/(1-2ρ(γ))`), as the paper writes `sk_L(γ)`.
* **Instance.** `instIsProbabilityMeasureLawZ` is needed to state `TendstoInDistribution` over `W.lawZ`; the only existing instance lives in the heavy module
  `BipolarBusemann.Internal.LocalLimit.Exhaust` (not importable cheaply), so a one-line instance is frozen in `Frozen/Defs/` under our namespace (no clash: different full name).
* **Half-law predicates.** `IsNegStableSubordinatorLaw α c μ := α<1 ∧ IsStrictStableLaw α c (-1) μ`, `IsSpectrallyPositiveStableLaw α c μ := 1<α ∧ IsStrictStableLaw α c 1 μ`.
  `LevyPartitionLaw` is a verbatim copy of DLQG1 `StablePartitionLaw` (generic, 12 lines; its home module has a 1,226-module closure, so it is copied with the Apache-2.0
  header and logged in `PROVENANCE.md`). The scale `c` is existentially quantified, as the paper does not name it (S1 P2/Q1).
* **Skewness argument.** Left half `IsStrictStableLaw (d/2) cL (-skL γ) μL`: `-skL` is the paper's "skewness `-sk_L`"; for SDP `-skS γ`.

**Why these predicates characterise the paper's objects.** A law on `CadlagLocalZero` with the partition formula is the law of a càdlàg Lévy process with exponent
`Ψ` (stationary independent increments, `E e^{iu(Z_t-Z_s)}=e^{-(t-s)Ψ(u)}`, the finite-dimensional laws determine a law on D). With `Ψ(u)=c|u|^α(1-iβtan(πα/2)sign u)`,
`α≠1`, this is exactly the class of strictly `α`-stable Lévy processes with skewness `β` (no shift term): for `α<1` the absence of a drift term is the only strict-stable choice; for
`α∈(1,2)` it is the mean-zero one. `β=-1,α<1` is the negative of a stable subordinator (Lévy measure on `(-∞,0)` only, no drift), `β=1,α>1` is spectrally positive. So "`-X|[0,∞)` is a
`d_L/2`-stable subordinator" and "`X|[0,∞)` is `d_S/2`-stable with only upward jumps" are equivalent to `IsNegStableSubordinatorLaw`/`IsSpectrallyPositiveStableLaw` (a classical
equivalence; variant B in §2.2 adds the path-level facts as extra conjuncts, if the author wants the words "subordinator"/"only upward jumps" literally visible).

**Non-vacuity plan.**
1. `stableExponent` is a plain function; its value was cross-checked against an explicit Lévy measure and an explicit lattice law (`fclt_levy.py`, §5).
2. `LevyPartitionLaw Ψ` is consistent: for `Ψ=0` it holds for the Dirac law at the zero path (a 20-line sanity lemma, packet `P8` appendix); for `Ψ=levyExponent α C^+ C^-` it holds for the limit law produced by `halfLine_fclt_stable` (§3.4, `P4b`).
3. `IsStrictStableLaw α c β` is satisfiable for **every** admissible `(α,c,β)`: `exists_isStrictStableLaw` (statement in §3.4; optional packet `P9`, ≈500 lines) = `halfLine_fclt_stable` applied to an explicit
   iid Pareto-type sequence, plus `levyExponent_eq_stableExponent` and a dilation `x↦λx` to reach the prescribed scale. Without `P9`, satisfiability at the parameters of Thm 1.6 for the triangulation weights follows from sealed
   `thm_1_6_*` itself (the limit law is the witness), which is the brief's "by the limit law itself".
4. `IsNegStableSubordinatorLaw` / `IsSpectrallyPositiveStableLaw` are `IsStrictStableLaw` plus a range condition: same witnesses with `β=∓1`.

### 2.2 Variants (all elaborated in `Stmt3.lean`)

```lean
/-! ### Variant R: literal real `k → ∞` -/

/-- `t ↦ k^{-2/d} X(⌊k t⌋)` for real `k` (junk `max k 1` below `k = 1`). -/
def busemannScalingPathReal (d : ℝ) (X : ℤ → ℤ) (k : ℝ) : WholeLineCadlag :=
  ⟨fun t => (max k 1) ^ (-(2 / d)) * (X ⌊max k 1 * t⌋ : ℝ),
    floorStep_isCadlag (fun j => (X j : ℝ)) _ (max k 1) (by positivity)⟩

theorem thm_1_6_ldp_real (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ (cR cL : ℝ) (μR μL : ProbabilityMeasure CadlagLocalZero),
      IsNegStableSubordinatorLaw (dL (gammaOf W) / 2) cR μR ∧
      IsStrictStableLaw (dL (gammaOf W) / 2) cL (-skL (gammaOf W)) μL ∧
      TendstoInDistribution
        (fun (k : ℝ) (ξ : ℤ → Step) => busemannScalingPathReal (dL (gammaOf W)) (X ξ) k) atTop
        wholeLineGlueZero (fun _ => W.lawZ)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) := by
  sorry

/-! ### Variant B: path-level conjuncts ("subordinator", "only upward jumps") -/

def IsNegStableSubordinatorLawB (α c : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  IsNegStableSubordinatorLaw α c μ ∧
    ∀ᵐ x ∂(μ : Measure CadlagLocalZero), Antitone x.1.1

def IsSpectrallyPositiveStableLawB (α c : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  IsSpectrallyPositiveStableLaw α c μ ∧
    ∀ᵐ x ∂(μ : Measure CadlagLocalZero), ∀ t : Set.Ici (0 : ℝ), Function.leftLim x.1.1 t ≤ x.1.1 t

/-! ### Supporting lemmas of the route (statements) -/

theorem gammaOf_spec (W : Weights) :
    0 < gammaOf W ∧ gammaOf W < Real.sqrt 2 ∧ W.rho = rhoOfGamma (gammaOf W) := by
  sorry

theorem rho_mem_Ioo (W : Weights) : -1 < W.rho ∧ W.rho < 0 := by
  sorry

theorem busemannScalingPath_eq (d : ℝ) (X : ℤ → ℤ) (k : ℕ) :
    busemannScalingPath d X k =
      ⟨fun t => (((k + 1 : ℕ) : ℝ)) ^ (-(1 / (d / 2))) * (X ⌊((k + 1 : ℕ) : ℝ) * t⌋ : ℝ),
        floorStep_isCadlag (fun j => (X j : ℝ)) _ ((k + 1 : ℕ) : ℝ) (by positivity)⟩ := by
  sorry

/-- Conditional helper (distinct name): the LDP scaling limit from the Thm 1.9 (va) tails. -/
theorem thm_1_6_ldp_of_thm_1_9 (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (cL : ℝ) (hcL : 0 < cL) (cp cm : ℝ) (hcp : 0 < cp) (hcm : 0 < cm)
    (h114 : (fun k : ℝ => W.lawZ.real {ξ | X ξ 1 - X ξ 0 < -k} - cL * k ^ (-(dL (gammaOf W) / 2)))
      =o[atTop] fun k : ℝ => k ^ (-(dL (gammaOf W) / 2)))
    (h115 : (fun k : ℝ => W.lawZ.real {ξ | k < X ξ 0 - X ξ (-1)} - cp * k ^ (-(dL (gammaOf W) / 2)))
      =o[atTop] fun k : ℝ => k ^ (-(dL (gammaOf W) / 2)))
    (h116 : (fun k : ℝ => W.lawZ.real {ξ | X ξ 0 - X ξ (-1) < -k} - cm * k ^ (-(dL (gammaOf W) / 2)))
      =o[atTop] fun k : ℝ => k ^ (-(dL (gammaOf W) / 2)))
    (hcm' : cm = -(W.rho) * 2 * cp) :
    ∃ (cR cL' : ℝ) (μR μL : ProbabilityMeasure CadlagLocalZero),
      IsNegStableSubordinatorLaw (dL (gammaOf W) / 2) cR μR ∧
      IsStrictStableLaw (dL (gammaOf W) / 2) cL' (-skL (gammaOf W)) μL ∧
      TendstoInDistribution
        (fun (k : ℕ) (ξ : ℤ → Step) => busemannScalingPath (dL (gammaOf W)) (X ξ) k) atTop
        wholeLineGlueZero (fun _ => W.lawZ)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) := by
  sorry
```

Variant L and the sanity lemma (`Stmt5.lean`; `levyJ/levyKappa/levyExponent` as in §3.4):

```lean
/-- The zero path as an element of `CadlagLocalZero`. -/
def zeroPath : CadlagLocalZero := ⟨⟨fun _ => 0, IsCadlag.const⟩, rfl⟩

/-- Sanity: the partition formula with `Ψ = 0` is satisfied by the Dirac law at the zero path. -/
theorem levyPartitionLaw_zero :
    LevyPartitionLaw (fun _ => 0) ⟨Measure.dirac zeroPath, inferInstance⟩ := by
  intro k t _ _ u
  simp [zeroPath]
```

```lean
/-- Variant L: the Lévy-form half-law predicate. -/
def IsLevyStableLaw (α Cp Cm : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  0 < α ∧ α < 2 ∧ α ≠ 1 ∧ 0 ≤ Cp ∧ 0 ≤ Cm ∧ 0 < Cp + Cm ∧
    LevyPartitionLaw (StableFCLT.levyExponent α Cp Cm) μ

theorem thm_1_6_ldp_levy (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ (CRm CLp CLm : ℝ) (μR μL : ProbabilityMeasure CadlagLocalZero),
      IsLevyStableLaw (dL (gammaOf W) / 2) 0 CRm μR ∧
      IsLevyStableLaw (dL (gammaOf W) / 2) CLm CLp μL ∧
      (CLm - CLp) / (CLm + CLp) = -skL (gammaOf W) ∧
      TendstoInDistribution
        (fun (k : ℕ) (ξ : ℤ → Step) => busemannScalingPath (dL (gammaOf W)) (X ξ) k) atTop
        wholeLineGlueZero (fun _ => W.lawZ)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) := by
  sorry
```

**Variant R (real `k`).** `busemannScalingPathReal`, `Tendsto ... (atTop : Filter ℝ)`. The literal reading of "as `k→∞`" with `⌊kt⌋`. It follows from the `ℕ`-version
by dilation: for `n=⌊k⌋`, `a=k/n∈[1,2)`, `path_k = a^{-1/α}·path_n(a·)`, and `(a,f)↦a^{-1/α}f(a·)` is continuous in the local J1 topology (J1 absorbs the time dilation: `d_{J1}(f,f(a·))≤|a-1|T`
uniformly in `f`); `continuous_dilate` (statement in §3.4) plus `Tendsto` of the product law (DLQG1 `tendsto_prod_of_tendsto`) gives it. About 800-1,200 lines (packet `P10`).

**Variant B (path-level conjuncts).** Adds `Antitone` a.s. (subordinator; true for the limit because the closed set of antitone paths contains all pre-limit paths by Prop 1.7(iii), Portmanteau) resp. `leftLim ≤ value`
(no downward jumps; closed under J1 limits via DLQG1 `cadlag_window_increment_tendsto_jump`). About 500 lines (packet `P11`). Not needed for the exponent-only default.

**Variant L (Lévy-form predicate).** `IsLevyStableLaw α Cp Cm μ := LevyPartitionLaw (levyExponent α Cp Cm) μ` with `levyExponent` the Lévy-Khintchine integral exponent of §1.3 (defined in §3.4, not the closed form).
The convention is then literally footnote 8 (the ratio `Cp:Cm` of jump intensities), with no `tan(πα/2)` and no Gamma function in the statement, and packet `P5` leaves the critical path. The trade-off is that
the statement is less recognisable as "stable with skewness `β`". C1 is proved from variant L by `levyExponent_eq_stableExponent` (`P5`), so L is the fallback if `P5` fails, and a re-route (AUTO) if
the author prefers it.

**Variant S (strong form).** Explicit scales `cR = Γ(1-α)cos(πα/2) c_L`, `cL = Γ(1-α)cos(πα/2)(c_L^++c_L^-)` for the `c_L` of Thm 1.9 (va). The proof of C1 produces them (§3.4, `P8`), so
S is a corollary stated as a graph node (S1 Q1 recommendation); freezing it would couple `thm_1_6` to the Thm 1.9 constants in the statement.


## 3. Route

### 3.1 Proof architecture

```
Prop 1.7 (i)-(iii) + Thm 1.9 (tails c_*, c_*^±, E ξ=0 for SDP)               [sealed anchors; P7 consumes]
   │  X(j) = twoSidedWalk(ξ) j  (X(0)=0 a.s.);  ξ_k independent, iid on k≥1 and on k≤0          (P7)
   ▼
whole-line stable FCLT for independent ξ_k with two-sided regularly varying tails  (wholeLine_fclt_stable, P6)
   │  halves ζ^R_j=ξ_{j+1}, ζ^L_j=-ξ_{-(j+1)} independent (UST Glue); product law; wholeLineGlueZero continuous (DLQG1);
   │  floor path − glue = K^{-1/α}ξ_0 → 0 in probability (Slutsky)
   ▼
half-line stable FCLT in the local J1 topology on CadlagLocalZero (halfLine_fclt_stable, P4)
   │  window tightness [DLQG1 scaledPartialSumWindow_isTight_{lt_one',gt_one}], fdd [DLQG1 tendsto_skewStable_processVector_law],
   │  Prokhorov + continuity times + projective realization on CadlagLocal [UST WindowLimit, HalfLineRealization, CutoffGlue]
   ▼
tail asymptotics ⇒ char. function expansion  1-κ_±|t|^α+o(|t|^α)   (charFun_expansion_of_regularTails, P2+P3)
   │  [DLQG1 truncated moment bounds] + new 3-range Abelian argument
   ▼
Lévy-form exponent  κ = -α(C⁺J+C⁻J̄)  →  c,β of the Samorodnitsky-Taqqu exponent  (levyExponent_eq_stableExponent, P5)
```

The generic route proves the *Lévy-form* partition law first (no Gamma function), then `P5` converts it to the frozen `stableExponent`.
Since the frozen predicate is a partition characteristic function, the UST modules that prove "mean zero", "only upward jumps", "nondegenerate" and
`IsStrictStableUpwardLevyLaw` (JumpClosed, JumpMass, PartitionJumps, UnifIntegrable, MeanZero, LevyFields: 1,344 lines) are not needed.

### 3.2 DLQG1 imports (policy AUTO-1)

`python3 -I tools/closure/clos.py <Module>` for each module (closures are DLQG1 modules only; every closure module lives under `DirectedDistances.Probability.*`;
`grep` for `KMSW|triangul|UIBOT|Boltzmann|bipolar` in the whole closure: no hits; the only imports outside Mathlib and DLQG1: none). All are already built
(`.lake/packages/DirectedDistances/.lake/build`). The set below is disjoint from the currently allowed set (`DLQG1Imports.lean`, 30 modules / 7,237 lines).

| Module (`DirectedDistances.Probability.`) | closure mods / lines | what we use |
|---|---|---|
| `WholeLineGlueLaw` | 45 / 13,580 | `CadlagLocalZero`, `wholeLineGlueZero`, `continuous_wholeLineGlueZero`, `tendsto_probabilityProduct_map_wholeLineGlueZero`, metric/Borel/Polish instances on `WholeLineCadlag`, `CadlagLocal` |
| `SkorokhodJ1WholeLineLocal` | 3 / 977 | `WholeLineCadlag`, cutoff metric |
| `SkorokhodFloorStep` | 2 / 389 | `floorStep_isCadlag` |
| `SkorokhodJ1LocalLawCriterionFinal` | 39 / 11,975 | `finiteCutoffWindows`, `tendsto_of_tendsto_finiteCutoffWindows`, topology on `CadlagLocal` |
| `SkorokhodJ1LocalProjectiveLimit` | 32 / 9,941 | `projectiveProbabilityOnInverseLimit` (used by UST `CutoffGlue`) |
| `SkorokhodJ1WindowConvergence` | 34 / 9,783 | `tendsto_of_tight_of_fdd`, `tendsto_map_windowEvalVec` |
| `SkorokhodJ1WindowContinuityTimes` | 30 / 7,987 | `continuityTimes`, countable complement |
| `SkorokhodJ1WindowCylinder` | 31 / 9,040 | cylinder σ-field = Borel on windows |
| `SkorokhodJ1WindowBorel` | 26 / 7,192 | `measurable_scaledPartialSumWindow`, Borel measurability of window maps |
| `SkorokhodJ1WindowDEvalInterior` | 23 / 5,546 | evaluation maps |
| `ScaledPartialSumWindow` | 25 / 6,954 | `partialSumZ`, `scaledPartialSumWindow` |
| `ScaledWindowModulusGtOne` | 34 / 12,315 | **`scaledPartialSumWindow_isTight_lt_one'`** (`0<ν<1`, no centering) and **`_gt_one`** (`1<ν<2`, mean zero); hypothesis only `P(|X|>x) ≤ C x^{-ν}` (two-sided) |
| `SkewedStableProcessFdd` | 9 / 1,152 | **`tendsto_skewStable_processVector_law`** (general `ν>0`, `κp κm`, `hexp` only) |
| `SkewedStableHexpOfPos` | 3 / 437 | `charFun_hexp_of_pos_expansion` (two-sided `hexp` from the `t>0` expansion) |
| `PowerTailBounds` | 1 / 661 | `exists_powerTailBound`, `truncated_first_moment_power_tail_bound` (`ν<1`), `truncated_second_moment_power_tail_bound` (`1<ν<2`), `tail_first_moment_power_tail_bound` (`ν>1`, includes `Integrable`) |
| `ProductLawConvergence` | 1 / 71 | `probabilityProduct`, `tendsto_prod_of_tendsto` |
| `TwoSidedFluctuation` | 2 / 918 | `twoSidedWalk` |

**Union of the 17 direct imports: 63 modules, 19,294 lines, all `Probability.*`.** Joint-import gate: a file importing all 17, `DLQG1Imports`, `BipolarBusemann.Frozen.Anchors.thm_1_6` and
`thm_1_7_i` elaborates without error (probe `Joint.lean`, 1.8 s). Rejected on size/specificity: `StableProcessPathSupport` (1,226 modules; exponent-2/3 hard-wired), all `Recursive.Busemann*` (triangulation-specific, 380-1,120 modules),
`Probability.HeavyTailMaximal/NoCenter` (not needed: window tightness is imported ready-made).

### 3.3 UST vendoring (`~/directed-distance-ust/DirectedUST/Infrastructure/LimitTheory/HeavyTail/*`, 28 files, 6,081 lines)

UST is the author's own project. Its closure for `HeavyTail.TwoSided` is 104 modules, 26,257 lines (38 UST modules, among them `Frozen.Probability.{Eucl,EvalAt,IsStrictStableUpwardLevyLaw,KMTMoment,ScalingPath,SignWalk}`,
`Frozen.Walk.{Step,Step_vec,WalkPos,ListWalkAt}`). **Only three Frozen imports occur in the files to vendor**: `ScalingPath` (Basic), `EvalAt` (Basic, LocalEval), `IsStrictStableUpwardLevyLaw` (LevyFields, not vendored). Replacing
them by two local definitions (`evalAt`, `scalingPathR α`) makes the closure of the vendored set = the 63 DLQG1 modules above + the vendored files (no UST `Frozen.*`).
No `set_option`, `sorry` or `native_decide` in any of the 28 files (grep).

| Class | Files (lines) | Action |
|---|---|---|
| exponent-free, vendored unchanged except namespace `DirectedUST.Infrastructure.HeavyTail → BipolarUniversality.StableFCLT` (and `evalAt`) | `Cutoff` 205, `CutoffGlue` 248, `DampedRestrict` 170, `WindowRestrict` 299, `LocalEval` 56, `LocalZero` 114, `LocalContinuity` 115, `HalfPathFdd` 89, `HalfLineRealization` 228, `Slutsky` 96, `HalfPathPartition` 174 (5 mentions of `psiKappa` → generic `ψ`), `Glue` 124 (`tendstoInDistribution_glue`, `indepFun_halfPathZero_halves`; import `Basic` instead of `MeanZero`) | **1,918 lines**, packet `P1` |
| exponent `3/2 → α`, `tailKappa c`/`psiKappa` → generic `κ : ℂ`, `2/3 → 1/α` | `Basic` 143, `WindowTight` 221, `WindowLimit` 612, `HalfPathWindow` 124, `HalfLinePair` 185 (single-law version), `Decomposition` 363, `TwoSided` 284 | **≈ 1,930 lines**, packets `P1`(Basic), `P4`, `P6` |
| not needed (our predicate is a partition formula) | `JumpClosed` 162, `JumpMass` 186, `PartitionJumps` 130, `UnifIntegrable` 314, `MeanZero` 310, `LevyFields` 242, `TailBounds` 145 | skipped |
| replaced by new general-`α` code | `TailExpansion` 498, `ImproperIntegral` 244 (`α=3/2`, one-sided, exponential lower tail) | rewritten in `P2`/`P3` (templates for the `layerKernel` bookkeeping) |

`import all DirectedDistances.Probability.SkorokhodJ1WholeLineLocal` occurs in `Decomposition` (kept; allowed by the module system, flagged in §6).

### 3.4 What must be built: exact statements and sizes

Sizes are Lean lines incl. statements, ±40%. All statements elaborated (`Stmt2.lean`, `Stmt4.lean`).

**(P2, P3) Tail asymptotics ⇒ characteristic-function expansion, general `α`, two-sided (≈ 1,600 lines).** Statement of the target:

```lean
theorem charFun_expansion_of_regularTails {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ) (hZ : Measurable Z)
    {α Cp Cm : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (hup : (fun x : ℝ => P.real {ω | x < Z ω} - Cp * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    (hlow : (fun x : ℝ => P.real {ω | x < -Z ω} - Cm * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    (hmean : 1 < α → Integrable Z P ∧ ∫ ω, Z ω ∂P = 0) :
    (fun t : ℝ => charFun (P.map Z) t -
        (1 - ((if 0 ≤ t then levyKappa α Cp Cm else star (levyKappa α Cp Cm)) *
          ((|t| ^ α : ℝ) : ℂ)))) =o[𝓝 0] fun t : ℝ => |t| ^ α := by
  sorry
```

with the Lévy-form constants

```lean
/-- `J(α) = ∫₀^∞ (e^{iy} - 1 - i y 1_{α>1}) y^{-α-1} dy`. -/
def levyJ (α : ℝ) : ℂ :=
  ∫ y in Set.Ioi (0 : ℝ),
    (Complex.exp (Complex.I * (y : ℂ)) - 1 - (if 1 < α then Complex.I * (y : ℂ) else 0)) *
      ((y ^ (-α - 1) : ℝ) : ℂ)

/-- `κ(α, Cp, Cm) = -α (Cp J + Cm conj J)`: the exponent at `u > 0` of the Lévy measure
`α Cp x^{-α-1} dx` on `(0,∞)` and `α Cm |x|^{-α-1} dx` on `(-∞,0)`. -/
def levyKappa (α Cp Cm : ℝ) : ℂ := -(α : ℂ) * ((Cp : ℂ) * levyJ α + (Cm : ℂ) * star (levyJ α))

def levyExponent (α Cp Cm : ℝ) (u : ℝ) : ℂ :=
  (if 0 ≤ u then levyKappa α Cp Cm else star (levyKappa α Cp Cm)) * ((|u| ^ α : ℝ) : ℂ)
```

Proof (new; UST's `α=3/2` layer-cake does not generalise to `α<1` because `E Z⁺=∞` there, so a three-range truncation is used for both regimes).
Write `φ(s)-1 = E[g_α(sZ)]` (`g_α(y)=e^{iy}-1-iy1_{α>1}`, using `E Z=0` when `α>1`), split `E[g_α(sZ);Z>0]` at `A/s` and `B/s`:
(small) `|E[g;0<Z≤A/s]| ≤ K A^{p}s^α`, `p=1-α` resp. `2-α`, from DLQG1 `truncated_{first,second}_moment_power_tail_bound` with `|g|≤y`, `≤y²/2`;
(large) `|E[g;Z>B/s]| ≤ K(B^{-α}+B^{1-α}1_{α>1})s^α` from the tail bound and `tail_first_moment_power_tail_bound`;
(middle) by Fubini on the finite interval, `s^{-α}E[g(sZ);A/s<Z≤B/s]` is an explicit integral of `g'(y)(s^{-α}F̄(y/s)-s^{-α}F̄(B/s))` which converges by dominated convergence (`s^{-α}F̄(y/s)→Cy^{-α}` uniformly on `[A,B]`, from `hup`) to `Cα∫_A^B g y^{-α-1}`.
Then an `ε`-argument and `A→0,B→∞`. The negative half is the conjugate (`g_α(-y)=\bar{g_α(y)}`), the `t<0` side is `charFun_hexp_of_pos_expansion`. Statements (`P2`):

```lean
/-- The test function `g_α(y) = e^{iy} - 1 - i y 1_{α>1}`. -/
def gAlpha (α : ℝ) (y : ℝ) : ℂ :=
  Complex.exp (Complex.I * (y : ℂ)) - 1 - (if 1 < α then Complex.I * (y : ℂ) else 0)

/-- `J(α)` is a convergent Lebesgue integral. -/
theorem integrableOn_gAlpha_rpow {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) :
    IntegrableOn (fun y : ℝ => gAlpha α y * ((y ^ (-α - 1) : ℝ) : ℂ)) (Ioi 0) := by
  sorry
```

```lean
/-- (T1-mid) Finite-window Abelian lemma: for `0 < A < B`,
`s^{-α} E[g_α(sZ); A/s < Z ≤ B/s] → C α ∫_A^B g_α(y) y^{-α-1} dy` as `s ↓ 0`. -/
theorem abelian_middle {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) {α C : ℝ} (hα0 : 0 < α)
    (hup : (fun x : ℝ => P.real {ω | x < Z ω} - C * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    Tendsto (fun s : ℝ => ((s ^ (-α) : ℝ) : ℂ) *
        ∫ ω in {ω | A / s < Z ω ∧ Z ω ≤ B / s}, gAlpha α (s * Z ω) ∂P)
      (𝓝[>] 0)
      (𝓝 (((C * α : ℝ) : ℂ) * ∫ y in Ioc A B, gAlpha α y * ((y ^ (-α - 1) : ℝ) : ℂ))) := by
  sorry
```

```lean
/-- (T1-one-sided) the Abelian limit on `Z > 0`. -/
theorem abelian_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) {α C : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (hup : (fun x : ℝ => P.real {ω | x < Z ω} - C * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    (hint : 1 < α → Integrable Z P) :
    Tendsto (fun s : ℝ => ((s ^ (-α) : ℝ) : ℂ) * ∫ ω in {ω | 0 < Z ω}, gAlpha α (s * Z ω) ∂P)
      (𝓝[>] 0)
      (𝓝 (((C * α : ℝ) : ℂ) * ∫ y in Ioi 0, gAlpha α y * ((y ^ (-α - 1) : ℝ) : ℂ))) := by
  sorry
```

(`abelian_small/large` are consequences of the DLQG1 moment lemmas; stated in `Stmt4.lean` as `abelian_small`, `abelian_large`; `integrable_of_powerTail` is DLQG1 `tail_first_moment_power_tail_bound.1`.)
`P3`: `charFun_expansion_of_regularTails` above (≈ 400 lines: positive and negative half, `κ` bookkeeping, `hmean`, `hexp` two-sided) and the tightness input

```lean
/-- (tightness input) the DLQG1 window tightness in both regimes with hypotheses stated by tails. -/
theorem halfWindow_isTight_of_regularTails {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ζ : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (ζ j))
    (hi : iIndepFun ζ P) (hd : ∀ j, IdentDistrib (ζ j) (ζ 0) P P)
    {α Cp Cm : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (hup : (fun x : ℝ => P.real {ω | x < ζ 0 ω} - Cp * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    (hlow : (fun x : ℝ => P.real {ω | x < -ζ 0 ω} - Cm * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    (hmean : 1 < α → Integrable (ζ 0) P ∧ ∫ ω, ζ 0 ω ∂P = 0) {T : ℝ} (hT : 0 < T) :
    IsTightMeasureSet (Set.range fun n : ℕ => P.map (scaledPartialSumWindow ζ α n hT)) := by
  sorry
```

**(P5) The Gamma phase (≈ 600 lines).**

```lean
/-- (P-CONST) The Gamma-function evaluation: the Lévy-form exponent is the Samorodnitsky–Taqqu exponent
with `c = Γ(1-α) cos(πα/2) (Cp + Cm)` and `β = (Cp - Cm)/(Cp + Cm)`. -/
theorem levyExponent_eq_stableExponent {α Cp Cm : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (hCp : 0 ≤ Cp) (hCm : 0 ≤ Cm) (hC : 0 < Cp + Cm) :
    0 < Real.Gamma (1 - α) * Real.cos (Real.pi * α / 2) * (Cp + Cm) ∧
    levyExponent α Cp Cm =
      stableExponent α (Real.Gamma (1 - α) * Real.cos (Real.pi * α / 2) * (Cp + Cm))
        ((Cp - Cm) / (Cp + Cm)) := by
  sorry
```

Proof: for `Re z>0`, `∫₀^∞ (e^{-zy}-1+zy1_{α>1}) y^{-α-1}dy = Γ(-α) z^α` (both sides holomorphic in `z`; equal for real `z>0` by one integration by parts and Mathlib `Complex.integral_cpow_mul_exp_neg_mul_Ioi`, then the identity theorem);
let `z→-i` by dominated convergence (`|e^{-zy}-1+zy|≤K min(y²,y)`-type bound). `Γ(1-α)cos(πα/2)>0` by `Real.Gamma_mul_Gamma_one_sub` and the sign of `Γ` on `(-1,0)`, `(0,1)`.
If `P5` stalls the frozen predicate switches to variant L (§2.2); nothing else changes.

**(P4) Half-line FCLT (≈ 1,350 lines).** Port of UST `WindowTight`, `WindowLimit`, `HalfPathWindow`, `HalfLinePair`: replace `3/2` by `α`, `tailKappa c` by `κ`; hypotheses of `halfWindow_limit_exists`: `hexp` and tightness (`P3`). Target:

```lean
/-- `t ↦ (k+1)^{-1/α} ∑_{j < ⌊(k+1) t⌋} ζ_j`. -/
def halfPathZero {Ω : Type*} (α : ℝ) (ζ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : CadlagLocalZero :=
  ⟨⟨fun t => (((k + 1 : ℕ) : ℝ)) ^ (-(1 / α)) * partialSumZ ζ ω ⌊((k + 1 : ℕ) : ℝ) * (t : ℝ)⌋, sorry⟩,
    sorry⟩

theorem halfLine_fclt_stable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ζ : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (ζ j)) (hi : iIndepFun ζ P)
    (hd : ∀ j, IdentDistrib (ζ j) (ζ 0) P P)
    {α Cp Cm : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (hup : (fun x : ℝ => P.real {ω | x < ζ 0 ω} - Cp * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    (hlow : (fun x : ℝ => P.real {ω | x < -ζ 0 ω} - Cm * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    (hmean : 1 < α → Integrable (ζ 0) P ∧ ∫ ω, ζ 0 ω ∂P = 0) :
    ∃ μ : ProbabilityMeasure CadlagLocalZero,
      LevyPartitionLaw (levyExponent α Cp Cm) μ ∧
      TendstoInDistribution (fun (k : ℕ) (ω : Ω) => halfPathZero α ζ k ω) atTop
        (id : CadlagLocalZero → CadlagLocalZero) (fun _ => P) (μ : Measure CadlagLocalZero) := by
  sorry
```

with `halfPathZero α ζ k`, the `(k+1)^{-1/α}` partial-sum path (`P1`, `Basic`).

**(P6) Whole-line reduction and glue (≈ 800 lines).**

```lean
/-- `t ↦ (k+1)^{-1/α} x ⌊(k+1) t⌋` as a whole-line càdlàg path. -/
def scalingPathR (α : ℝ) (x : ℤ → ℝ) (k : ℕ) : WholeLineCadlag :=
  ⟨fun t => (((k + 1 : ℕ) : ℝ)) ^ (-(1 / α)) * x ⌊((k + 1 : ℕ) : ℝ) * t⌋,
    floorStep_isCadlag x _ ((k + 1 : ℕ) : ℝ) (by positivity)⟩

theorem wholeLine_fclt_stable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℤ → Ω → ℝ) (hm : ∀ k, Measurable (ξ k)) (hind : iIndepFun ξ P)
    (hidR : ∀ k : ℤ, 1 ≤ k → IdentDistrib (ξ k) (ξ 1) P P)
    (hidL : ∀ k : ℤ, k ≤ 0 → IdentDistrib (ξ k) (ξ 0) P P)
    {α CRp CRm CLp CLm : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (hRup : (fun x : ℝ => P.real {ω | x < ξ 1 ω} - CRp * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    (hRlow : (fun x : ℝ => P.real {ω | x < -ξ 1 ω} - CRm * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    (hLup : (fun x : ℝ => P.real {ω | x < ξ 0 ω} - CLp * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    (hLlow : (fun x : ℝ => P.real {ω | x < -ξ 0 ω} - CLm * x ^ (-α)) =o[atTop] fun x : ℝ => x ^ (-α))
    (hmeanR : 1 < α → Integrable (ξ 1) P ∧ ∫ ω, ξ 1 ω ∂P = 0)
    (hmeanL : 1 < α → Integrable (ξ 0) P ∧ ∫ ω, ξ 0 ω ∂P = 0) :
    ∃ μR μL : ProbabilityMeasure CadlagLocalZero,
      LevyPartitionLaw (levyExponent α CRp CRm) μR ∧
      LevyPartitionLaw (levyExponent α CLm CLp) μL ∧
      TendstoInDistribution
        (fun (k : ℕ) (ω : Ω) => scalingPathR α (fun j => twoSidedWalk ξ j ω) k) atTop
        wholeLineGlueZero (fun _ => P)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) := by
  sorry
```

Port of UST `Decomposition` (`glue_apply_sub_scalingPathR`, `dist_scalingPathR_glue_le`, `continuous/measurable_scalingPathR`) and `TwoSided` (assembly, Slutsky). The left half uses `ζ^L_j = -ξ_{-(j+1)}`, hence the swap `(CLm,CLp)` in the exponent.

**(P0) `ρ ∈ (-1,0)` and γ (≈ 500 lines).**

```lean
theorem gammaOf_spec (W : Weights) :
    0 < gammaOf W ∧ gammaOf W < Real.sqrt 2 ∧ W.rho = rhoOfGamma (gammaOf W) := by
  sorry

theorem rho_mem_Ioo (W : Weights) : -1 < W.rho ∧ W.rho < 0 := by
  sorry
```

Proof of `rho_mem_Ioo`: `E L=E R=0` ((1.4)), every step has `L·R≤0` and `ν(1,-1)>0` gives `Cov(L,R)<0`; `ρ=-1` forces `L/σ_L+R/σ_R=0` a.s., the east step gives `σ_L=σ_R`, the face steps then have `x=y` (`ω_{a,b}>0⇒a=b`), contradicting (1.3). (The `W.nu = Measure.sum (nuMass • dirac)` sums are the main bookkeeping.)
`gammaOf_spec`: `arccos` is the inverse of `cos` on `[0,π]`, `ρ∈(-1,0) ⇒ γ²π/4∈(0,π/2)`.

**(P7, P8) Busemann-specific assembly (≈ 1,600 lines).** (i) `busemannScalingPath_eq` and the identification `X ξ j = twoSidedWalk (k ↦ (X ξ k - X ξ (k-1) : ℝ)) j ξ` for a.e. `ξ` (telescoping, `X ξ 0 = 0` from `IsBusemann`), measurability and independence from `thm_1_7_i`,
identical distribution from `thm_1_7_ii`, `ξ_1 ≤ -1` / `≥ -1` from `thm_1_7_iii`. (ii) from the Thm 1.9 anchors: the six tail hypotheses of `wholeLine_fclt_stable` with
`(CRp,CRm)=(0,c_L)`, `(CLp,CLm)=(c_L^+,c_L^-)` (LDP) resp. `(c_S,0)`, `(c_S^+,c_S^-)` (SDP), plus `hmean` (SDP: Thm 1.9 last sentence; integrability from `tail_first_moment_power_tail_bound`). Positivity `c^±>0` needs `σ_Lσ_R>0`, `ν(1,-1)>0`, `-ρ>0`.
(iii) scale and skewness bookkeeping: `c_L^-/c_L^+ = -2ρ` (resp. `c_S^+/c_S^- = -2ρ`), `(c^- - c^+)/(c^- + c^+) = -sk` (resp. via `rhoOfGamma`), `Γ(1-α)cos(πα/2)>0` and `levyExponent_eq_stableExponent`. The exact conditional helper whose hypotheses are the Thm 1.9 anchors (distinct name, replaced by the sealed anchors at seal time):

```lean
/-- Conditional helper (distinct name): the LDP scaling limit from the Thm 1.9 (va) tails. -/
theorem thm_1_6_ldp_of_thm_1_9 (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (cL : ℝ) (hcL : 0 < cL) (cp cm : ℝ) (hcp : 0 < cp) (hcm : 0 < cm)
    (h114 : (fun k : ℝ => W.lawZ.real {ξ | X ξ 1 - X ξ 0 < -k} - cL * k ^ (-(dL (gammaOf W) / 2)))
      =o[atTop] fun k : ℝ => k ^ (-(dL (gammaOf W) / 2)))
    (h115 : (fun k : ℝ => W.lawZ.real {ξ | k < X ξ 0 - X ξ (-1)} - cp * k ^ (-(dL (gammaOf W) / 2)))
      =o[atTop] fun k : ℝ => k ^ (-(dL (gammaOf W) / 2)))
    (h116 : (fun k : ℝ => W.lawZ.real {ξ | X ξ 0 - X ξ (-1) < -k} - cm * k ^ (-(dL (gammaOf W) / 2)))
      =o[atTop] fun k : ℝ => k ^ (-(dL (gammaOf W) / 2)))
    (hcm' : cm = -(W.rho) * 2 * cp) :
    ∃ (cR cL' : ℝ) (μR μL : ProbabilityMeasure CadlagLocalZero),
      IsNegStableSubordinatorLaw (dL (gammaOf W) / 2) cR μR ∧
      IsStrictStableLaw (dL (gammaOf W) / 2) cL' (-skL (gammaOf W)) μL ∧
      TendstoInDistribution
        (fun (k : ℕ) (ξ : ℤ → Step) => busemannScalingPath (dL (gammaOf W)) (X ξ) k) atTop
        wholeLineGlueZero (fun _ => W.lawZ)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) := by
  sorry
```

**Non-vacuity lemma (optional `P9`, ≈ 500 lines).**

```lean
theorem exists_isStrictStableLaw {α c β : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) (hc : 0 < c)
    (hβ0 : -1 ≤ β) (hβ1 : β ≤ 1) : ∃ μ, IsStrictStableLaw α c β μ := by
  sorry
```

**Real `k` (optional `P10`, ≈ 1,000 lines).**

```lean
/-- Dilation `D_a f (t) = a^{-1/α} f (a t)` on whole-line càdlàg paths. -/
def dilate (α a : ℝ) (ha : 0 < a) (f : WholeLineCadlag) : WholeLineCadlag :=
  ⟨fun t => a ^ (-(1 / α)) * f.1 (a * t), sorry⟩

/-- Joint continuity of the dilation in `(a, f)` on `a > 0` (local J1; time-change argument). -/
theorem continuous_dilate (α : ℝ) (hα : 0 < α) :
    Continuous (fun p : Set.Ioi (0 : ℝ) × WholeLineCadlag => dilate α p.1.1 p.1.2 p.2) := by
  sorry
```


## 4. Packet list

Owned files live under `BipolarUniversality/Infrastructure/StableFCLT/` (generic; `Frozen`-free) and `BipolarUniversality/Internal/Thm16/` (Busemann-specific). All packets Sonnet; every worker brief repeats `briefs/_hard_rules.md`.
Lines are Lean lines including statements (±40%); no file over 1,500 lines. Namespaces: `BipolarUniversality.StableFCLT` (generic), `BipolarUniversality.Thm16` (assembly).
Frozen text (orchestrator, after the author packet): `Frozen/Defs/{rhoOfGamma,dL,dS,skL,skS,gammaOf,instIsProbabilityMeasureLawZ,stableExponent,LevyPartitionLaw,IsStrictStableLaw,IsNegStableSubordinatorLaw,IsSpectrallyPositiveStableLaw,busemannScalingPath}.lean`
(13 files) and `Frozen/Anchors/{thm_1_6_ldp,thm_1_6_sdp}.lean`; none of the packets edits them. Until the anchors are sealed and the definitions frozen, packets work with the same text in their own files under distinct names only if
the orchestrator prefers; the default is that `P0`-`P6` use only the generic `StableFCLT` predicates (`levyExponent`, `LevyPartitionLaw` copy) and are independent of the freeze.

| ID | Content | Owned files | Depends on | Lines | Risk | Model |
|---|---|---|---|---|---|---|
| **P0** | `rho_mem_Ioo`, `gammaOf_spec`, `rhoOfGamma` facts, `dL/dS/skL/skS` range lemmas (`α_L∈(1/2,1)`, `α_S∈(1,3/2)`, `|sk|<1`) | `Internal/Thm16/Rho.lean`, `Internal/Thm16/Params.lean` | Busemann `Weights`, `sigmaL_pos`, `rho_sq_le_one` (Internal.Walk.Donsker) | 500 | low-med | Sonnet |
| **P1** | `Basic` (`evalAt`, `halfPath/halfPathZero α`, `scalingPathR α`, measurability, `levyJ/levyKappa/levyExponent` defs, `LevyPartitionLaw` copy) + vendored exponent-free UST files (§3.3, 12 files) | `StableFCLT/{Basic,Cutoff,CutoffGlue,DampedRestrict,WindowRestrict,LocalEval,LocalZero,LocalContinuity,HalfPathFdd,HalfPathPartition,HalfLineRealization,Slutsky,Glue}.lean` | DLQG1 imports (§3.2) | 2,100 | low (mechanical) | Sonnet |
| **P2** | `integrableOn_gAlpha_rpow`, `abelian_middle`, `abelian_small/large`, `abelian_pos` (three-range Abelian lemma, both regimes) | `StableFCLT/Tail/{Integrand,AbelianMiddle,AbelianPos}.lean` | DLQG1 `PowerTailBounds`; Mathlib | 1,000 | **med-high** | Sonnet; **Fable if a Sonnet attempt stalls** |
| **P3** | `charFun_expansion_of_regularTails` (two-sided, `κ` bookkeeping, `hmean`, conj, `hexp`), `halfWindow_isTight_of_regularTails` | `StableFCLT/Tail/{CharFun,TightnessInput}.lean` | P2, P1 (`levyKappa`) | 600 | medium | Sonnet |
| **P4** | `halfWindow_fdd`, `halfWindow_limit(_exists)`, `halfLine_local_single`, **`halfLine_fclt_stable`** | `StableFCLT/{WindowTight,WindowLimit,HalfPathWindow,HalfLine}.lean` | P1, P3 | 1,350 | medium | Sonnet |
| **P5** | `levyJ` Gamma phase, `levyExponent_eq_stableExponent` (+ positivity of `c`) | `StableFCLT/LevyConstant/{GammaPhase,Exponent}.lean` | none (Mathlib Gamma, holomorphy, `P1` defs `levyJ`) | 600 | **med-high** | Sonnet; **Fable if stalled**; fallback: variant L |
| **P6** | `scalingPathR` glue estimate, `wholeLine_fclt_stable` | `StableFCLT/{Decomposition,WholeLine}.lean` | P4, P1 | 800 | medium | Sonnet |
| **P7** | Reduction `X ↦ ξ`, independence/identical distribution from `thm_1_7_*`, tails and `hmean` hypotheses from Thm 1.9, `c^±>0`, skewness/scale bookkeeping | `Internal/Thm16/{Reduction,Tails}.lean` | P0, sealed `thm_1_7_i/ii/iii` (or the conditional form), Thm 1.9 anchors for the final form | 1,100 | medium | Sonnet |
| **P8** | `thm_1_6_{ldp,sdp}_of_thm_1_9` (conditional helper names) and the seal providers `Internal/Thm16/{Ldp,Sdp}.lean`; sealing by the orchestrator | `Internal/Thm16/{Ldp,Sdp}.lean` | P5, P6, P7, frozen defs | 500 | low | Sonnet |
| P9 (opt.) | `exists_isStrictStableLaw` (Pareto-type iid sequence, dilation of the path space) | `StableFCLT/NonVacuity.lean` | P4, P5 | 500 | medium | Sonnet |
| P10 (opt.) | `continuous_dilate`, real-`k` statement (variant R) | `StableFCLT/{Dilate,RealK}.lean` | P6/P8 | 1,000 | **med-high** | Sonnet, Fable candidate |
| P11 (opt.) | path-level conjuncts (variant B): closed set of antitone paths, no negative jumps under J1 limits | `StableFCLT/PathProps.lean` | P8 | 500 | medium | Sonnet |

Core total ≈ 8,550 lines (of which ≈ 3,850 are mechanical vendoring/porting), optional ≈ 2,000. (The M0 survey's 4,000-7,000 estimate did not count the vendored part.)

**Order (two-agent cap, no Fable running with another Fable).** Critical path `P2 → P3 → P4 → P6 → P7 → P8`; `P1 → P4`; `P5 → P8`; `P0 → P7`.
Waves: `(P2 ∥ P1)` → `(P3 ∥ P5)` → `(P4 ∥ P0)` → `(P6 ∥ P7-reduction)` → `(P7-tails ∥ P9)` → `P8` → (`P10`, `P11` if ruled in).
`P0-P6` are independent of the statement freeze and of Thm 1.9 (their statements are generic); `P7`'s tail part and `P8`'s final form need the sealed Thm 1.9 anchors; before that they use the conditional helper
`thm_1_6_*_of_thm_1_9` (distinct name, hypotheses = the (1.14)-(1.21) shape), which is then specialised by one line when the anchors seal. Oracles for workers: `tools/ref/fclt_levy.py` (constants, skewness, glue).

**Per-packet acceptance.** Each packet ends with `lake env lean` on its files, `#print axioms` of every public theorem (propext/Classical.choice/Quot.sound only), `tools/closure/clos.py` for each new import, `tools/name_clash.py`, and a joint-import probe with `DLQG1Imports` and `bipolarbusemann` anchors.

## 5. Numerics (`tools/ref/fclt_levy.py`, pure standard library)

`python3 -I tools/ref/fclt_levy.py selftest` (all groups; about 9 s):

* `gamma_phase`: `J(α)` by Simpson plus Taylor and asymptotic tail versus `-Γ(1-α)/α e^{-iπα/2}`: error `< 8e-7` for `α∈{0.55,0.7,0.9,1.1,1.25,1.45}`.
* `kappa`: `κ = -α(C^+J + C^-\bar J) = c(1-iβ tan(πα/2))`, `c=Γ(1-α)cos(πα/2)(C^++C^-)>0`, `β=(C^+-C^-)/(C^++C^-)` to 1e-12 for 24 `(α,C^+,C^-)`; `Re κ>0`; LDP right half `β=-1`; SDP right half `β=+1`.
* `charfun`: exact characteristic functions of lattice laws `P(Z=±k)=C^±(k^{-α}-(k+1)^{-α})` (mean-centred for `α>1`) satisfy `(1-φ(t))/t^α → κ` (six cases; Aitken-extrapolated relative error `≤ 0.7%`, raw error shrinks monotonically as `t↓`).
* `skew`: for `γ∈{0.2,0.7,1.0,1.3,1.41}`: `ρ=-cos(γ²π/4)∈(-1,0)`, `α_L∈(1/2,1)`, `α_S∈(1,3/2)`, `(c^+-c^-)/(c^++c^-)=sk_L` from (1.17) and `sk_S=-sk_L` from (1.21), the reversed half has `β=-sk`, `√((4/π)arccos(-ρ))=γ`; `sk_L∈(-1/3,1)`, so `β_left∈(-1,1/3)`.
* `glue`: the floor path equals the glue of the two half paths for `t≥0` and differs by the constant `-K^{-1/α}ξ_0` for `t<0` (all 161 sample times).


## 6. Risks

1. **`P2` (three-range Abelian lemma) is the only genuinely new analysis**; no template handles `α<1` (UST's layer cake needs `E Z⁺<∞`). Mitigation: the argument is elementary (finite-interval Fubini + dominated convergence + two moment bounds that DLQG1 already proves); oracle in `fclt_levy.py charfun`; Fable fallback.
2. **`P5` (Gamma phase).** Mathlib has `Complex.integral_cpow_mul_exp_neg_mul_Ioi` only for real rates; the oscillatory case needs analytic continuation (holomorphy of a parametric integral). Fallback: variant L removes `P5` from the critical path (one author-visible statement change, AUTO-eligible re-route if the author agrees).
3. **Port of `WindowLimit`/`HalfLineRealization`** is mechanical but long; each UST file compiles without `set_option`, so none is needed. `Decomposition` uses `import all DirectedDistances.Probability.SkorokhodJ1WholeLineLocal`; if the gate rejects `import all`, the three private-name uses must be replaced by public lemmas (small).
4. **Import weight.** 63 DLQG1 modules / 19,294 lines (already built, disjoint from the current allowed set). Elaboration of downstream files is fast (probe files load in 2 s); the risk is only name clashes, mitigated by namespaces and the joint-import gate (passed for the 17 modules, `DLQG1Imports`, the Busemann anchors).
5. **Statement-surface subtleties.** (a) `IsProbabilityMeasure W.lawZ` instance must be frozen locally (§2.1). (b) `gammaOf` depends on `ρ∈(-1,0)` which `bipolarbusemann` does not prove (`P0`); until `P0` lands the `rhoOfGamma` identity is unavailable but the statements elaborate. (c) The scale `c` is not pinned (∃ form, S1 P2).
   (d) `TendstoInDistribution` is on `ℕ` with the `k+1` shift (variant R for the literal real `k`).
6. **Tail-hypothesis form.** The Thm 1.9 anchors may be stated with `k:ℕ` and `<`/`≤` mixed; `P7` carries a small conversion lemma (`P(X<-k)` for integer-valued `X`, `⌊k⌋^{-α}~k^{-α}`, UST `Transfer.tail_transfer`-style); the generic route uses `x:ℝ`, `x < Z`, `x < -Z`, `=o(x^{-α})` (the form of DLQG1 `exists_powerTailBound`).
7. **`α` boundary.** The generic route needs `α≠1`; Thm 1.6 has `α_L<1<α_S` strictly because `γ∈(0,√2)` (`P0`). `γ=0` (`ρ=-1`, §1.5) is outside Thm 1.6.
8. **Disk.** About 7 GB free; the 63 DLQG1 modules are already built; the new files add a few hundred MB of oleans; real-`k` and the optional packets are the only large additions. No whole-project build is needed by any packet.
9. **Double counting with the Thm 1.9 design.** `P7`/`P8` consume the Thm 1.9 anchors in the exact shape `∃ c>0, ... =o(...)` for real `k`; if the Thm 1.9 anchor uses `ℕ`, only the conversion lemma changes.

## 7. Questions the author must rule on

Everything else (hypothesis shape `(W,X,hX,hB)`, `TendstoInDistribution` form, literal `(1.13)` definitions, `k↦k+1` shift, the `gammaOf` closed form, local instance, copy of `StablePartitionLaw`, vendoring) is AUTO-eligible under PLAN §10 (follows earlier rulings or is mechanical).

**Q-A. Negative-time convention (queued in `next-packet-pending.md`).** Default: DLQG1's right-continuous reversal; i.e. `μL` is the law of `s ↦ X((-s)-)` and the whole-line limit is `wholeLineGlueZero`. Equivalent to the paper's wording in the sense of finite-dimensional laws (no fixed jumps). Alternatives: state the limit as a pair of independent processes on D([0,∞)) and the convergence of the pair `(X|[0,∞), X((-·)-)|[0,∞))`; or on D(ℝ) with the càdlàg modification of `t↦X(-t)` taken as part of the definition.
**Q-B. Stable-law predicate.** Default C1: closed Samorodnitsky-Taqqu exponent `c|u|^α(1-iβ tan(πα/2)sign u)`, subordinator `=β=-1,α<1`, spectrally positive `=β=1,α>1`, skewness `-sk` for the reversed half. Alternatives: (L) Lévy-Khintchine integral form (footnote 8 literal, no Gamma function in the statement); (B) add the path-level conjuncts (`Antitone` a.s., `leftLim ≤ value`), `+500` lines; confirm that "skewness `β`" means the footnote-8 jump-intensity convention (we verified it equals the S-T `β`).
**Q-C. Statement strength.** Default: existential scales `cR, cL>0` (the paper does not name them; S1 P2/Q1). Alternative: also freeze the explicit scales (variant S, proof already produces them); this ties `thm_1_6` to the constants of Thm 1.9 in its statement.
**Q-D. `k→∞`.** Default: `k∈ℕ`, with `k` replaced by `k+1` as in the already-approved UST `scalingPath` (AUTO-eligible). Alternative: literal real `k` (variant R), `+1,000` lines and a Fable-candidate packet.
**Q-E. The space.** Confirm that "local Skorokhod topology on ℝ" is DLQG1's `WholeLineCadlag` with Billingsley's weighted local-J1 metric (windows `[-m-1,m+1]` with continuous cutoffs; separable, complete-metrisable), the topology already used for [BG25, Thm 1.6]; the alternative would be the Lindvall/Whitt local-uniform-on-compacts-after-time-changes topology, which is expected to induce the same topology.

Recommended defaults: Q-A default, Q-B C1 (L as AUTO fallback if `P5` fails), Q-C existential, Q-D `ℕ`, Q-E confirm.


## Appendix A. P0 lemmas proved in the spike

These four lemmas (inverse of (1.10), skew bookkeeping for the LDP, alpha ranges) elaborated with no errors and no sorry, as a standalone Mathlib-only file. P0 can start from them; its size estimate (500 lines) is conservative.

```lean
noncomputable section
namespace T

def rhoOfGamma (γ : ℝ) : ℝ := -Real.cos (γ ^ 2 * Real.pi / 4)
def dL (γ : ℝ) : ℝ := 2 - γ ^ 2 / 2
def dS (γ : ℝ) : ℝ := 2 + γ ^ 2 / 2
def skL (γ : ℝ) : ℝ := (1 + 2 * rhoOfGamma γ) / (1 - 2 * rhoOfGamma γ)
def gam (ρ : ℝ) : ℝ := Real.sqrt (4 / Real.pi * Real.arccos (-ρ))

/-- `gam ρ` inverts (1.10) on `ρ ∈ (-1,0)`. -/
theorem gam_spec {ρ : ℝ} (h1 : -1 < ρ) (h0 : ρ < 0) :
    0 < gam ρ ∧ gam ρ < Real.sqrt 2 ∧ ρ = rhoOfGamma (gam ρ) := by
  have hpi := Real.pi_pos
  have hac_pos : 0 < Real.arccos (-ρ) := Real.arccos_pos.mpr (by linarith)
  have hac_lt : Real.arccos (-ρ) < Real.pi / 2 := by
    rw [Real.arccos_lt_pi_div_two]; linarith
  have hsq : (gam ρ) ^ 2 = 4 / Real.pi * Real.arccos (-ρ) := by
    unfold gam; rw [Real.sq_sqrt]; positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold gam; apply Real.sqrt_pos.mpr; positivity
  · have : (gam ρ) ^ 2 < 2 := by
      rw [hsq]
      calc 4 / Real.pi * Real.arccos (-ρ) < 4 / Real.pi * (Real.pi / 2) := by gcongr
        _ = 2 := by field_simp; ring
    have h2 : 0 ≤ gam ρ := Real.sqrt_nonneg _
    calc gam ρ = Real.sqrt ((gam ρ)^2) := (Real.sqrt_sq h2).symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) this
  · unfold rhoOfGamma
    rw [hsq]
    have : 4 / Real.pi * Real.arccos (-ρ) * Real.pi / 4 = Real.arccos (-ρ) := by field_simp
    rw [this, Real.cos_arccos (by linarith) (by linarith)]; ring

/-- Skewness bookkeeping, LDP: `c⁻/c⁺ = -2ρ` gives `(c⁻-c⁺)/(c⁻+c⁺) = -sk_L`. -/
theorem skew_ldp {γ cp cm : ℝ} (hcp : 0 < cp) (hρ : rhoOfGamma γ < 1 / 2)
    (h : cm = -(rhoOfGamma γ) * 2 * cp) :
    (cm - cp) / (cm + cp) = -skL γ := by
  unfold skL
  have h1 : 1 - 2 * rhoOfGamma γ ≠ 0 := by linarith
  have h2 : cm + cp ≠ 0 := by
    have : cm + cp = cp * (1 - 2 * rhoOfGamma γ) := by rw [h]; ring
    rw [this]; exact mul_ne_zero hcp.ne' h1
  rw [div_eq_iff h2]
  field_simp
  rw [h]; ring

/-- Range: `α_L = d_L/2 ∈ (1/2,1)` and `α_S = d_S/2 ∈ (1,3/2)` for `γ∈(0,√2)`. -/
theorem alpha_ranges {γ : ℝ} (h0 : 0 < γ) (h1 : γ < Real.sqrt 2) :
    1 / 2 < dL γ / 2 ∧ dL γ / 2 < 1 ∧ 1 < dS γ / 2 ∧ dS γ / 2 < 3 / 2 := by
  have hs : γ ^ 2 < 2 := by
    have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  unfold dL dS
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_pos_of_pos h0]

end T
end
```

## Appendix B. Commands run

- `lake env lean .lake/probes/fclt/{Stmt1..Stmt5,Joint,Try1}.lean`: all elaborate; only `sorry` warnings in Stmt*, none in Try1 and Joint.
- `python3 -I tools/closure/clos.py <Module>` for the 17 DLQG1 modules (sizes in section 3.2).
- `python3 -I tools/ref/fclt_levy.py selftest all`: all groups pass.
- No `#print axioms` is reported, since no public theorem was proved (statements use sorry in probes). The probes under `.lake/probes/fclt/` were deleted after copying their text into this document.
