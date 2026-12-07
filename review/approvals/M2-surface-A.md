# M2 surface A: statement-surface draft (everything except Sections 7/8)

STATUS: COMPLETE (draft for author approval). Probe tree: `.lake/probes/surface/` (`Defs/`, `Anchors/`, `Checks/`).
Build: `.lake/probes/surface/build.sh Defs/<Name> Anchors/<name> ...` (Lean options of the lakefile passed explicitly).
Elaboration: all 23 Defs and 36 Anchors elaborate individually (only `sorry` warnings on anchors); `Checks/Joint.lean` imports all and `#check`s every anchor with no errors (`Checks/joint-output.txt` shows the elaborated statements); `Checks/ReexportProofs.lean` shows each re-export anchor is provable from the dependency (14 statements).

Legend: AUTO = re-export or earlier ruling (AUTO-2/4/7/10/11, R1); NEEDS APPROVAL = new statement for the author. Fidelity to the PDF (`source/universality.pdf`) is the criterion; each file below is given in full.

## Global open questions
1. Thm 1.6: negative-time convention (DLQG1 right-continuous reversal); local-J1 whole-line space; real k vs integer k+1.
2. Stable-law predicate via the characteristic exponent (`LevyPartitionLaw`, copy of DLQG1 `StablePartitionLaw`; provenance log needed).
3. Scales as `exists` versus explicit constants.
4. G/H defined as integrals against `lawZ`; the equivalence with the sums (4.1)/(4.2) is a graph node.
5. Extra conjuncts: Summable/non-vanishing in Prop 4.3; Integrable conjuncts in the centered Thm 1.9(vb).
6. Cor 4.8 per event versus the (A,B) form; Prop 4.6 "independent copies" via marginal laws.
7. Prop 4.7 only for the leftmost geodesic with an a.s. isSome conjunct.
8. Prop 5.7(a) stated on the full r0 (strengthening). Half-disk defs duplicated between Infrastructure `Harmonic` and the frozen surface namespace.
9. Lemma 3.5: all-representatives `FacesIn`; J a `Set Step` containing east; constant C as `exists >= 0`.
10. `Weights` requires eta > 0 while the paper says eta in (0,1) (equivalent given (1.3); dependency version reused).
11. Examples: all seven are new statements; the `exists!` clause for q in strong Baxter and poset-by-edges.
12. Hard-rule 12 (name clashes): all names are in `BipolarUniversality.*`; no clash with the dependency namespaces found.

## Definitions

### Def `EEvent` (event E_{k,i,j}) - AUTO/needs approval with its using anchors

File `Defs/EEvent.lean`:

```lean
module

public import BipolarUniversality.Frozen.Defs.tauNeg

/-!
# `EEvent`: the events `E^k_{ij}`

(4.8), `paper.txt:L1714-1718`, PDF p. 29: for `i ≥ k ≥ 1` and `j ≥ 0`,
`E^k_{ij} := {𝓛(τ) = -k and 𝒵(τ) - 𝒵(τ - 1) = (-i, j)}`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann

/-- `E^k_{ij} = {𝓛(τ) = -k and 𝒵(τ) - 𝒵(τ - 1) = (-i, j)}` (4.8) (with `τ < ∞` implicit in the paper; `τ = n`
for a natural number `n`), as a set of two-sided step sequences. -/
def EEvent (k i j : ℕ) : Set (ℤ → Step) :=
  {ξ | ∃ n : ℕ, tauNeg ξ = (n : ℕ∞) ∧ (Zwalk ξ n).1 = -(k : ℤ) ∧
    Zwalk ξ n - Zwalk ξ ((n : ℤ) - 1) = (-(i : ℤ), (j : ℤ))}

end BipolarUniversality
```

### Def `FacesIn` (faces of a map lie in J) - AUTO/needs approval with its using anchors

File `Defs/FacesIn.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.isoSetoid
public import BipolarBusemann.Frozen.Maps.faceCount
public import BipolarBusemann.Frozen.Maps.IsMnLR

/-!
# `FacesIn`: maps all of whose non-external faces have types coming from a step subset `𝒥`

Lemma 3.5, `paper.txt:L1526-1553`, PDF p. 26 (second bullet): "bipolar-oriented maps with `n` total edges, having only
non-external faces of type `(y+1, -x+1)` with `(x, y) ∈ 𝒥 \ {(1,-1)}`".  Here `(x, y)` is the step vector, so for the
frozen `Step.face x y` (the step `(-x, y)`, `x, y ≥ 0`) the face type is `(y + 1, x + 1)` as in (1.6).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann

/-- The class `c ∈ M_{n,ℓ,r}` has only non-external faces of types `(y + 1, x + 1)` with `Step.face x y ∈ 𝒥`: for every
representative `M` of `c` and every type `(a, b)` of which `M` has a non-external face, `(a, b) = (y + 1, x + 1)` for some
`Step.face x y ∈ 𝒥`. (Face counts are isomorphism invariants, so "every representative" is "some representative".) -/
def FacesIn (𝒥 : Set Step) {n ℓ r : ℕ} (c : Mnlr n ℓ r) : Prop :=
  ∀ M : Rep n ℓ r, Quotient.mk (isoSetoid n ℓ r) M = c →
    ∀ a b : ℕ, faceCount M.1 M.2.1.noMissing a b ≠ 0 →
      ∃ x y : ℕ, Step.face x y ∈ 𝒥 ∧ a = y + 1 ∧ b = x + 1

end BipolarUniversality
```

### Def `IsNegStableSubordinatorLaw` (alpha<1, beta=-1) - AUTO/needs approval with its using anchors

File `Defs/IsNegStableSubordinatorLaw.lean`:

```lean
module

public import BipolarUniversality.Frozen.Defs.IsStrictStableLaw

/-!
# `IsNegStableSubordinatorLaw`: the negative of an `α`-stable subordinator

Theorem 1.6, LDP case, `paper.txt:L416-419`, PDF p. 8: "`-X|[0,∞)` is a `d_L/2`-stable subordinator".  A strictly
`α`-stable Lévy process (`α < 1`, no drift) whose negative is a subordinator is the one with skewness `β = -1`
(all jumps downward).
-/

@[expose] public section

namespace BipolarUniversality

open MeasureTheory DirectedDistances.Probability

/-- `μ` is the law of the negative of a strictly `α`-stable subordinator with scale `c`: `α < 1` and `μ` is strictly
stable with skewness `-1`. -/
def IsNegStableSubordinatorLaw (α c : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  α < 1 ∧ IsStrictStableLaw α c (-1) μ

end BipolarUniversality
```

### Def `IsSpectrallyPositiveStableLaw` (alpha>1, beta=1) - AUTO/needs approval with its using anchors

File `Defs/IsSpectrallyPositiveStableLaw.lean`:

```lean
module

public import BipolarUniversality.Frozen.Defs.IsStrictStableLaw

/-!
# `IsSpectrallyPositiveStableLaw`: an `α`-stable Lévy process with only upward jumps

Theorem 1.6, SDP case, `paper.txt:L420-424`, PDF p. 8: "`X|[0,∞)` is a `d_S/2`-stable Lévy process with only upward
jumps".  For `α ∈ (1, 2)` the strictly stable (centered) process with only upward jumps is the one with skewness `β = 1`.
-/

@[expose] public section

namespace BipolarUniversality

open MeasureTheory DirectedDistances.Probability

/-- `μ` is the law of a strictly `α`-stable Lévy process with scale `c` and only upward jumps: `1 < α` and `μ` is strictly
stable with skewness `1`. -/
def IsSpectrallyPositiveStableLaw (α c : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  1 < α ∧ IsStrictStableLaw α c 1 μ

end BipolarUniversality
```

### Def `IsStrictStableLaw` (predicate for strictly alpha-stable law with skewness beta) - AUTO/needs approval with its using anchors

File `Defs/IsStrictStableLaw.lean`:

```lean
module

public import BipolarUniversality.Frozen.Defs.stableExponent
public import BipolarUniversality.Frozen.Defs.LevyPartitionLaw

/-!
# `IsStrictStableLaw`: strictly `α`-stable Lévy process with scale `c` and skewness `β`

Theorem 1.6, `paper.txt:L408-424`, PDF p. 8 ("here, all stable processes are strictly stable"; skewness in the
sense of footnote 8).
-/

@[expose] public section

namespace BipolarUniversality

open MeasureTheory DirectedDistances.Probability

/-- `μ` is the law (on càdlàg paths started at `0`) of a strictly `α`-stable Lévy process, `0 < α < 2`, `α ≠ 1`, with
scale `c > 0` and skewness `β ∈ [-1, 1]`: the Lévy process with characteristic exponent `stableExponent α c β`. -/
def IsStrictStableLaw (α c β : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  0 < α ∧ α < 2 ∧ α ≠ 1 ∧ 0 < c ∧ -1 ≤ β ∧ β ≤ 1 ∧ LevyPartitionLaw (stableExponent α c β) μ

end BipolarUniversality
```

### Def `LevyPartitionLaw` (copy of DLQG1 `StablePartitionLaw` (Apache-2.0, needs attribution and PROVENANCE entry)) - AUTO/needs approval with its using anchors

File `Defs/LevyPartitionLaw.lean`:

```lean
module

public import DirectedDistances.Probability.WholeLineGlueLaw

/-!
# `LevyPartitionLaw`: law of a Lévy process with a prescribed characteristic exponent

Theorem 1.6, `paper.txt:L408-424`, PDF p. 8 ("stable Lévy process").  Copy of DLQG1's
`StablePartitionLaw` (Apache-2.0, `DirectedDistances/PaperProofs/Section1/BusemannConvergenceIdentified.lean`),
generic in the exponent `Ψ`; copied because the home module of the original has a very large import closure.
-/

@[expose] public section

namespace BipolarUniversality

open MeasureTheory DirectedDistances.Probability

/-- `μ` is the law, on càdlàg paths started at `0`, of a Lévy process whose increment over a time interval of length
`h` has characteristic function `exp (-h Ψ(u))`: the joint characteristic function of the consecutive increments over
every partition `0 = t₀ ≤ t₁ ≤ … ≤ t_k` is `∏ⱼ exp (-(tⱼ₊₁ - tⱼ) Ψ(uⱼ))` (stationary independent increments with
exponent `Ψ`, zero drift location). -/
def LevyPartitionLaw (Ψ : ℝ → ℂ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  ∀ (k : ℕ) (t : Fin (k + 1) → Set.Ici (0 : ℝ)),
    (t 0 : ℝ) = 0 → Monotone t → ∀ u : Fin k → ℝ,
    (∫ x : CadlagLocalZero, Complex.exp
      (((∑ j : Fin k, u j * (x.1.1 (t j.succ) - x.1.1 (t j.castSucc)) : ℝ) : ℂ) * Complex.I)
        ∂(μ : Measure CadlagLocalZero)) =
      ∏ j : Fin k, Complex.exp
        (-((((t j.succ : ℝ) - (t j.castSucc : ℝ) : ℝ) : ℂ) * Ψ (u j)))

end BipolarUniversality
```

### Def `busemannScalingPath` (rescaled path, local-J1 whole-line space (DLQG1)) - AUTO/needs approval with its using anchors

File `Defs/busemannScalingPath.lean`:

```lean
module

public import DirectedDistances.Probability.SkorokhodFloorStep
public import DirectedDistances.Probability.WholeLineGlueLaw

/-!
# `busemannScalingPath`: the rescaled Busemann function `{k^{-2/d} X(⌊k t⌋)}_{t ∈ ℝ}`

Theorem 1.6, `paper.txt:L408-424`, PDF p. 8.  A real-valued càdlàg path on `ℝ`, i.e. a point of the whole-line càdlàg
space with the local Skorokhod metric (DLQG1 `WholeLineCadlag`).
-/

@[expose] public section

namespace BipolarUniversality

open DirectedDistances.Probability

/-- The rescaled floor path `t ↦ k^{-2/d} 𝒳(⌊k t⌋)` of Theorem 1.6, for a Busemann function `X : ℤ → ℤ` (`X k = 𝒳(k)`),
a real scale `k` and an exponent `d`, as an element of the whole-line càdlàg space. For `k < 1` the value is the junk path
for `max k 1` (so that the path is càdlàg for every `k`); only `k → ∞` is ever used. -/
noncomputable def busemannScalingPath (d : ℝ) (X : ℤ → ℤ) (k : ℝ) : WholeLineCadlag :=
  ⟨fun t => (max k 1) ^ (-(2 / d)) * (X ⌊max k 1 * t⌋ : ℝ),
    floorStep_isCadlag (fun j => (X j : ℝ)) _ (max k 1) (by positivity)⟩

end BipolarUniversality
```

### Def `charFunG` (G(t) as an integral against lawZ; sum form is a graph node) - AUTO/needs approval with its using anchors

File `Defs/charFunG.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# `charFunG`: the characteristic function `G` of the increment `𝒳(1) - 𝒳(0)`

(2.1) and (2.4) (`paper.txt:L1066-1075`, `paper.txt:L1103-1112`, PDF p. 18) and (4.1), (4.2) (`paper.txt:L1585-1600`,
PDF p. 27): `G(t) = E[e^{-it𝒳(1)}]` in the LDP case and `G(t) = E[e^{it𝒳(1)}]` in the SDP case, where
`𝒳(1) = 𝒳(1) - 𝒳(0)` is the increment of the Busemann function.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory

/-- `G(t) = E[exp(-i t (X(1) - X(0)))]` (LDP) resp. `E[exp(i t (X(1) - X(0)))]` (SDP), for a version `X` of the
Busemann function `𝒳 : ℤ → ℤ` of `M_{0,∞}`, as an integral over the law `W.lawZ` of the walk. The argument `t` is
complex so that `Ψ(y) = G(i y)` of (2.1), (2.5) is the same function; for real `t` it is the `G` of (4.1), (4.2)
(the integral equals the sum `∑_k g(k) e^{∓itk}` over `k ≤ -1` resp. `k ≥ -1` because of the support property of
Proposition 1.7 (iii)). -/
noncomputable def charFunG (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (t : ℂ) : ℂ :=
  ∫ ξ, Complex.exp ((match xdp with | .ldp => -Complex.I | .sdp => Complex.I) * t *
    ((X ξ 1 - X ξ 0 : ℤ) : ℂ)) ∂W.lawZ

end BipolarUniversality
```

### Def `charFunH` (H(t) analogously) - AUTO/needs approval with its using anchors

File `Defs/charFunH.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# `charFunH`: the characteristic function `H` of the increment `𝒴(1) - 𝒴(0)`

(2.1) and (2.4) (`paper.txt:L1066-1075`, `paper.txt:L1103-1112`, PDF p. 18) and (4.1), (4.2) (`paper.txt:L1585-1600`,
PDF p. 27), and the display after Proposition 4.2 (PDF p. 28): `H(t) = E[e^{-it𝒴(1)}]` in the LDP case and
`H(t) = E[e^{it𝒴(1)}]` in the SDP case, where `𝒴(1) = 𝒴(1) - 𝒴(0)` is the increment of the Busemann function `𝒴`
along the leftmost directed path `β_0^V`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory

/-- `H(t) = E[exp(-i t (Y(1) - Y(0)))]` (LDP) resp. `E[exp(i t (Y(1) - Y(0)))]` (SDP), for a version `Y` of the
Busemann function `𝒴 : ℤ≥0 → ℤ` of `M_{0,∞}` along `{y_k}_{k ≥ 0}`, as an integral over the law `W.lawZ`.
The argument `t` is complex so that `Φ(y) = H(i y)` of (2.1), (2.5) is the same function. -/
noncomputable def charFunH (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (t : ℂ) : ℂ :=
  ∫ ξ, Complex.exp ((match xdp with | .ldp => -Complex.I | .sdp => Complex.I) * t *
    ((Y ξ 1 - Y ξ 0 : ℤ) : ℂ)) ∂W.lawZ

end BipolarUniversality
```

### Def `dL` (d_L = 2 - gamma^2/2) - AUTO/needs approval with its using anchors

File `Defs/dL.lean`:

```lean
module

public import Mathlib.Basic.Real.Basic

/-!
# `dL`: the LDP exponent

(1.13), `paper.txt:L406-410`, PDF p. 8: `d_L(γ) = 2 - γ²/2`.
-/

@[expose] public section

namespace BipolarUniversality

/-- `d_L(γ) = 2 - γ² / 2` (1.13). -/
noncomputable def dL (γ : ℝ) : ℝ := 2 - γ ^ 2 / 2

end BipolarUniversality
```

### Def `dS` (d_S = 2 + gamma^2/2) - AUTO/needs approval with its using anchors

File `Defs/dS.lean`:

```lean
module

public import Mathlib.Basic.Real.Basic

/-!
# `dS`: the SDP exponent

(1.13), `paper.txt:L406-410`, PDF p. 8: `d_S(γ) = 2 + γ²/2`.
-/

@[expose] public section

namespace BipolarUniversality

/-- `d_S(γ) = 2 + γ² / 2` (1.13). -/
noncomputable def dS (γ : ℝ) : ℝ := 2 + γ ^ 2 / 2

end BipolarUniversality
```

### Def `gammaOf` (inverse of (1.10) on rho in (-1,0)) - AUTO/needs approval with its using anchors

File `Defs/gammaOf.lean`:

```lean
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import BipolarBusemann.Frozen.Diffusive.Weights_rho

/-!
# `gammaOf`: the parameter `γ` of the weights

(1.10), `paper.txt:L284-290`, PDF p. 6: "we also fix `γ ∈ (0, √2)` so that `ρ = -cos(γ² π / 4) ∈ (-1, 0)`".
The number `γ` is the unique solution in `(0, √2)` of this equation; it is given by the inverse formula
`γ = √((4/π) arccos(-ρ))`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann

/-- The parameter `γ` of (1.10) attached to a set of weights `W`: `γ = √((4/π) arccos(-ρ))`, where
`ρ = ρ(Ω)` is the correlation of (1.9) (the frozen `Weights.rho`). For `ρ ∈ (-1, 0)` this is the unique
`γ ∈ (0, √2)` with `ρ = -cos(γ² π / 4)`. -/
noncomputable def gammaOf (W : Weights) : ℝ := Real.sqrt (4 / Real.pi * Real.arccos (-W.rho))

end BipolarUniversality
```

### Def `halfDiskOpen` (open half disk) - AUTO/needs approval with its using anchors

File `Defs/halfDiskOpen.lean`:

```lean
module

public import Mathlib.Analysis.Complex.Basic

/-!
# `halfDiskOpen`: the open half-disc `D°`

Proposition 5.7, `paper.txt:L3004-L3010`, PDF p. 48: `D° = {z ∈ ℍ⁺ : 0 < |z| < r₀}` with `ℍ⁺` the open upper half-plane.
Same definition as `BipolarUniversality.Harmonic.halfDiskOpen` of `Infrastructure/Harmonic/Prop57.lean`.
-/

@[expose] public section

namespace BipolarUniversality

/-- The open half-disc `D° = {z | 0 < Im z, 0 < |z| < r₀}` of Proposition 5.7. -/
def halfDiskOpen (r₀ : ℝ) : Set ℂ := {z | 0 < z.im ∧ 0 < ‖z‖ ∧ ‖z‖ < r₀}

end BipolarUniversality
```

### Def `halfDiskPunctured` (half disk with 0) - AUTO/needs approval with its using anchors

File `Defs/halfDiskPunctured.lean`:

```lean
module

public import Mathlib.Analysis.Complex.Basic

/-!
# `halfDiskPunctured`: the punctured closed half-disc `D⁺`

Proposition 5.7, `paper.txt:L3004-L3010`, PDF p. 48: `D⁺ = {z ∈ closed upper half-plane : 0 < |z| < r₀}`.
Same definition as `BipolarUniversality.Harmonic.halfDiskPunctured` of `Infrastructure/Harmonic/Prop57.lean`
(a different full name; the infrastructure module cannot be imported by the frozen surface because it contains the
proof of Proposition 5.7).
-/

@[expose] public section

namespace BipolarUniversality

/-- The punctured closed half-disc `D⁺ = {z | 0 ≤ Im z, 0 < |z| < r₀}` of Proposition 5.7. -/
def halfDiskPunctured (r₀ : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ 0 < ‖z‖ ∧ ‖z‖ < r₀}

end BipolarUniversality
```

### Def `instIsProbabilityMeasureLawZ` (instance) - AUTO/needs approval with its using anchors

File `Defs/instIsProbabilityMeasureLawZ.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instIsProbabilityMeasureNu

/-!
# `instIsProbabilityMeasureLawZ`: `W.lawZ` is a probability measure

Companion of the frozen `BipolarBusemann.Weights.lawZ` (`paper.txt:L711-712`, the law of the bi-infinite walk with
i.i.d. steps of law `ν`). Needed to state convergence in distribution over `W.lawZ` (Theorem 1.6); the only existing
instance of the dependency lives in a heavy internal module that frozen statements may not import.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory

/-- The law `W.lawZ` of the i.i.d. bi-infinite walk with step law `ν` is a probability measure. -/
instance instIsProbabilityMeasureLawZ (W : Weights) : IsProbabilityMeasure W.lawZ := by
  unfold Weights.lawZ; infer_instance

end BipolarUniversality
```

### Def `laplacePhi` (Phi(y)=H(iy)) - AUTO/needs approval with its using anchors

File `Defs/laplacePhi.lean`:

```lean
module

public import BipolarUniversality.Frozen.Defs.charFunH

/-!
# `laplacePhi`: the Laplace transform `Φ(y) = H(iy)`

(2.1) and (2.5), `paper.txt:L1066-1075`, `paper.txt:L1103-1112`, PDF p. 18.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann

/-- The Laplace transform `Φ(y) = H(i y)`, `y ≥ 0` (2.1), (2.5): `E[e^{y 𝒴(1)}]` in the LDP case,
`E[e^{-y 𝒴(1)}]` in the SDP case. -/
noncomputable def laplacePhi (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (y : ℝ) : ℂ :=
  charFunH W xdp Y (Complex.I * y)

end BipolarUniversality
```

### Def `laplacePsi` (Psi(y)=G(iy)) - AUTO/needs approval with its using anchors

File `Defs/laplacePsi.lean`:

```lean
module

public import BipolarUniversality.Frozen.Defs.charFunG

/-!
# `laplacePsi`: the Laplace transform `Ψ(y) = G(iy)`

(2.1) and (2.5), `paper.txt:L1066-1075`, `paper.txt:L1103-1112`, PDF p. 18.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann

/-- The Laplace transform `Ψ(y) = G(i y)`, `y ≥ 0` (2.1), (2.5): `E[e^{y 𝒳(1)}]` in the LDP case,
`E[e^{-y 𝒳(1)}]` in the SDP case. -/
noncomputable def laplacePsi (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (y : ℝ) : ℂ :=
  charFunG W xdp X (Complex.I * y)

end BipolarUniversality
```

### Def `rhoOfGamma` ((1.10)) - AUTO/needs approval with its using anchors

File `Defs/rhoOfGamma.lean`:

```lean
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# `rhoOfGamma`: the correlation `ρ` as a function of `γ`

(1.10), `paper.txt:L284-290`, PDF p. 6: `ρ = -cos(γ² π / 4)`.
-/

@[expose] public section

namespace BipolarUniversality

/-- `ρ(γ) = -cos(γ² π / 4)`, the relation (1.10) between the correlation `ρ ∈ (-1, 0)` and the parameter
`γ ∈ (0, √2)`. -/
noncomputable def rhoOfGamma (γ : ℝ) : ℝ := -Real.cos (γ ^ 2 * Real.pi / 4)

end BipolarUniversality
```

### Def `skL` ((1+2rho)/(1-2rho)) - AUTO/needs approval with its using anchors

File `Defs/skL.lean`:

```lean
module

public import BipolarUniversality.Frozen.Defs.rhoOfGamma

/-!
# `skL`: the LDP skewness

(1.13), `paper.txt:L406-410`, PDF p. 8: `sk_L(γ) = (1 + 2ρ) / (1 - 2ρ)` with `ρ = -cos(γ² π / 4)` from (1.10).
-/

@[expose] public section

namespace BipolarUniversality

/-- `sk_L(γ) = (1 + 2ρ) / (1 - 2ρ)` (1.13), with `ρ = rhoOfGamma γ` the correlation attached to `γ` by (1.10). -/
noncomputable def skL (γ : ℝ) : ℝ := (1 + 2 * rhoOfGamma γ) / (1 - 2 * rhoOfGamma γ)

end BipolarUniversality
```

### Def `skS` (negative of skL) - AUTO/needs approval with its using anchors

File `Defs/skS.lean`:

```lean
module

public import BipolarUniversality.Frozen.Defs.rhoOfGamma

/-!
# `skS`: the SDP skewness

(1.13), `paper.txt:L406-410`, PDF p. 8: `sk_S(γ) = -(1 + 2ρ) / (1 - 2ρ)` with `ρ = -cos(γ² π / 4)` from (1.10).
-/

@[expose] public section

namespace BipolarUniversality

/-- `sk_S(γ) = -(1 + 2ρ) / (1 - 2ρ)` (1.13), with `ρ = rhoOfGamma γ` the correlation attached to `γ` by (1.10). -/
noncomputable def skS (γ : ℝ) : ℝ := -((1 + 2 * rhoOfGamma γ) / (1 - 2 * rhoOfGamma γ))

end BipolarUniversality
```

### Def `stableExponent` (Samorodnitsky-Taqqu exponent, matches footnote 8) - AUTO/needs approval with its using anchors

File `Defs/stableExponent.lean`:

```lean
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic

/-!
# `stableExponent`: characteristic exponent of a strictly stable Lévy process

Footnote 8 and Theorem 1.6, `paper.txt:L408-424`, `paper.txt:L449-452`, PDF p. 8: "all stable processes are
strictly stable", skewness parameter `β ∈ (-1, 1)` defined through the jump counts `N_u^±`.  The standard
(Samorodnitsky–Taqqu) exponent of a strictly `α`-stable law, `α ≠ 1`, with scale `c > 0` and skewness `β`.
-/

@[expose] public section

namespace BipolarUniversality

/-- The characteristic exponent of a strictly `α`-stable Lévy process (`α ≠ 1`) with scale `c` and skewness `β`
(the parametrisation in which `β = (C⁺ - C⁻)/(C⁺ + C⁻)` for Lévy measure `α C^± |x|^{-α-1} dx`, i.e. the paper's
footnote 8): `Ψ(u) = c |u|^α (1 - i β tan(π α / 2) sign u)`, so that `E exp(i u Z_t) = exp(-t Ψ(u))`. -/
noncomputable def stableExponent (α c β : ℝ) (u : ℝ) : ℂ :=
  (c : ℂ) * ((|u| ^ α : ℝ) : ℂ) *
    (1 - Complex.I * (β : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ) *
      ((if 0 < u then (1 : ℝ) else if u < 0 then -1 else 0 : ℝ) : ℂ))

end BipolarUniversality
```

### Def `tauNeg` (first strictly negative time) - AUTO/needs approval with its using anchors

File `Defs/tauNeg.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Zwalk

/-!
# `tauNeg`: the stopping time `τ`

(4.7), `paper.txt:L1700-1712`, PDF p. 29: `τ := inf{n ≥ 1 : 𝓛(n) < 0}`, for the KMSW encoding walk
`𝒵 = (𝓛, 𝓡) : ℤ≥0 → ℤ²` of `(M_{0,∞}, λ_0)`, normalised by `𝒵(0) = (0, 0)`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann

/-- `τ = inf{n ≥ 1 : 𝓛(n) < 0}` (4.7), in `ℕ∞` (`⊤` if the set is empty), for the walk `𝒵 = Zwalk ξ` with increments
`ξ 1, ξ 2, …` (the increments of the walk of `M_{0,∞}`). -/
noncomputable def tauNeg (ξ : ℤ → Step) : ℕ∞ :=
  ⨅ n ∈ {n : ℕ | 1 ≤ n ∧ (Zwalk ξ n).1 < 0}, (n : ℕ∞)

end BipolarUniversality
```

### Def `weightRepJ` (weight restricted to face types in J) - AUTO/needs approval with its using anchors

File `Defs/weightRepJ.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.faceCount
public import BipolarBusemann.Frozen.Maps.IsMnLR
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.NNReal.Defs

/-!
# `weightRepJ`: the weight `∏_{(x,y) ∈ 𝒥 \ {(1,-1)}} (ω_{y+1,-x+1})^{f_{y+1,-x+1}(𝔪)}` of (3.5)

Lemma 3.5, (3.5), `paper.txt:L1540-1553`, PDF p. 26: the product runs over the face steps `(x, y) ∈ 𝒥 \ {(1,-1)}`
(in the notation of the lemma, `x ≤ 0` the first coordinate of the step vector, face type `(y+1, -x+1)`); with the
frozen `Step.face x y` (the step `(-x, y)`) the factor is `ω_{y+1, x+1} ^ f_{y+1, x+1}`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann
open scoped NNReal

/-- `∏_{(x,y) ∈ 𝒥 \ {(1,-1)}} (ω_{y+1,x+1})^{f_{y+1,x+1}(M)}` for a representative `M ∈ M_{n,ℓ,r}` (a `finprod`; only
finitely many exponents are nonzero; the factor of an absent face type is `1`, `0^0 = 1`). -/
noncomputable def weightRepJ (ω : ℕ+ → ℕ+ → ℝ≥0) (𝒥 : Set Step) {n ℓ r : ℕ} (M : Rep n ℓ r) : ℝ≥0 :=
  ∏ᶠ p : ℕ × ℕ, ∏ᶠ (_ : Step.face p.1 p.2 ∈ 𝒥),
    ω p.2.succPNat p.1.succPNat ^ faceCount M.1 M.2.1.noMissing (p.2 + 1) (p.1 + 1)

end BipolarUniversality
```

## Anchors

### `cor_4_8` - NEEDS APPROVAL

- Source: Cor. 4.8
- Faithfulness note: Per-event formulation (map of conditional measure = map of product measure).

File `Anchors/cor_4_8.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step_vec
public import BipolarUniversality.Frozen.Defs.charFunG
public import BipolarUniversality.Frozen.Defs.charFunH
public import BipolarUniversality.Frozen.Defs.EEvent
public import Mathlib

/-!
# Corollary 4.8 (decomposition of `𝒳(0) - 𝒳(-1)`)

`paper.txt:L2316-2336`, PDF pp. 37-38 (Corollary 4.8, (4.23); proof: telescoping and Proposition 4.6).  Let `A = ∑_{i ≥ 1, j ≥ 0} ∑_{k=1}^i (i+1-k) 1_{E^k_{ij}}` and `B = ∑_{i ≥ 1, j ≥ 0} ∑_{k=1}^i (j+1) 1_{E^k_{ij}}`.  Conditionally on all events `E^k_{ij}` and on the pair `(A,B)`, `𝒳(0) - 𝒳(-1) =ᵈ -𝒴'(A) + 𝒳'(B)`, where `𝒴', 𝒳'` are mutually independent copies of `𝒴`, `𝒳`, independent of all events `E^k_{ij}` and of `(A,B)`.
Formalization: the events `E^k_{ij}` (`i ≥ k ≥ 1`, `j ≥ 0`, `ν(-i,j) > 0`) are the atoms of positive probability of the σ-algebra generated by the events and `(A,B)`, and on `E^k_{ij}` the pair is the constant `(A,B) = (i+1-k, j+1)`; the statement is therefore, for each such event, that the conditional law of `𝒳(0) - 𝒳(-1)` is the law of `-𝒴'(i+1-k) + 𝒳'(j+1)` for independent copies, i.e. the image of the product measure `W.lawZ ⊗ W.lawZ` under `(ξ, ξ') ↦ -Y ξ (i+1-k) + X ξ' (j+1)`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Corollary 4.8. For `i ≥ k ≥ 1`, `j ≥ 0` with `ν(-i,j) > 0`: conditionally on `E^k_{ij}` (on which `(A,B) = (i+1-k, j+1)`),
`𝒳(0) - 𝒳(-1) =ᵈ -𝒴'(i+1-k) + 𝒳'(j+1)` with `𝒴', 𝒳'` independent copies of `𝒴`, `𝒳`. -/
theorem cor_4_8 (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i) (hν : 0 < W.nuMass (Step.face i j)) :
    (cond W.lawZ (EEvent k i j)).map (fun ξ => X ξ 0 - X ξ (-1)) =
      (W.lawZ.prod W.lawZ).map
        (fun p : (ℤ → Step) × (ℤ → Step) => -(Y p.1 (i + 1 - k)) + X p.2 (j + 1)) := by
  sorry

end BipolarUniversality
```

### `example_baxter` - NEEDS APPROVAL

- Source: Section 1.4 example (R1)
- Faithfulness note: Existence of a `Weights` with the stated nu, rho, gamma. Numerical check in `scratch/chk_examples.py` passed.

File `Anchors/example_baxter.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarUniversality.Frozen.Defs.gammaOf
public import Mathlib

/-!
# Section 1.4: uniform bipolar-oriented maps and Baxter permutations

`paper.txt:L691-712`, PDF p. 12.  `ω_{a,b} = 2^{-(a+b)}`, `a, b ≥ 1`: `ν(1,-1) = 1/2`, `ν(-x,y) = 2^{-x-y-3}` for `x, y ≥ 0`, `ρ = -1/2` and `γ = √(4/3)`.
Formalized as: there is a `Weights` structure (i.e. weights satisfying (1.3)-(1.5), with some `η > 0`) whose `ω` is the displayed
one and whose step law `ν` (`Weights.nuMass`: `ν(1,-1) = nuMass east`, `ν(-x,y) = nuMass (face x y)`) and parameters
`ρ` (`Weights.rho`, (1.9)) and `γ` (`gammaOf`, (1.10)) are the stated ones.  Steps not listed have `ν`-mass `0` (they have no weight).
This is the §1.4 batch of ruling R1 (the [BGSP26] forward references are out of scope); the numerical approximations in the text are not stated.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann
open scoped NNReal ENNReal

/-- §1.4, uniform bipolar-oriented maps (Baxter permutations): `ω_{a,b} = 2^{-(a+b)}`; `ν(1,-1) = 1/2`, `ν(-x,y) = 2^{-x-y-3}`,
`ρ = -1/2`, `γ = √(4/3)`. -/
theorem example_baxter :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b = (1 / 2 : ℝ≥0) ^ ((a : ℕ) + (b : ℕ))) ∧
      W.nuMass Step.east = 1 / 2 ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) = (1 / 2 : ℝ≥0∞) ^ (x + y + 3)) ∧
      W.rho = -1 / 2 ∧ gammaOf W = Real.sqrt (4 / 3) := by
  sorry

end BipolarUniversality
```

### `example_kangulation` - NEEDS APPROVAL

- Source: Section 1.4 example (R1)
- Faithfulness note: Existence of a `Weights` with the stated nu, rho, gamma. Numerical check in `scratch/chk_examples.py` passed.

File `Anchors/example_kangulation.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarUniversality.Frozen.Defs.gammaOf
public import Mathlib

/-!
# Section 1.4: bipolar-oriented `k`-angulations

`paper.txt:L713-728`, PDF p. 12.  Fix `k ≥ 3`.  `ω_{a,b} = 2/((k-1)(k-2)) 1_{a+b=k}`: `ν(1,-1) = (k-2)/k`, `ν(-x,y) = 2/(k(k-1)) 1_{x+y=k-2}` for `x, y ≥ 0`, `ρ = -1/2` and `γ = √(4/3)`.
Formalized as: there is a `Weights` structure (i.e. weights satisfying (1.3)-(1.5), with some `η > 0`) whose `ω` is the displayed
one and whose step law `ν` (`Weights.nuMass`: `ν(1,-1) = nuMass east`, `ν(-x,y) = nuMass (face x y)`) and parameters
`ρ` (`Weights.rho`, (1.9)) and `γ` (`gammaOf`, (1.10)) are the stated ones.  Steps not listed have `ν`-mass `0` (they have no weight).
This is the §1.4 batch of ruling R1 (the [BGSP26] forward references are out of scope); the numerical approximations in the text are not stated.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann
open scoped NNReal ENNReal

/-- §1.4, bipolar-oriented `k`-angulations (`k ≥ 3`): `ω_{a,b} = 2/((k-1)(k-2)) 1_{a+b=k}`; `ν(1,-1) = (k-2)/k`,
`ν(-x,y) = 2/(k(k-1)) 1_{x+y=k-2}`, `ρ = -1/2`, `γ = √(4/3)`. -/
theorem example_kangulation (k : ℕ) (hk : 3 ≤ k) :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b =
        if (a : ℕ) + (b : ℕ) = k then 2 / (((k - 1 : ℕ) : ℝ≥0) * ((k - 2 : ℕ) : ℝ≥0)) else 0) ∧
      W.nuMass Step.east = ((k - 2 : ℕ) : ℝ≥0∞) / (k : ℝ≥0∞) ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) =
        if x + y = k - 2 then 2 / ((k : ℝ≥0∞) * ((k - 1 : ℕ) : ℝ≥0∞)) else 0) ∧
      W.rho = -1 / 2 ∧ gammaOf W = Real.sqrt (4 / 3) := by
  sorry

end BipolarUniversality
```

### `example_poset_edges` - NEEDS APPROVAL

- Source: Section 1.4 example (R1)
- Faithfulness note: Existence of a `Weights` with the stated nu, rho, gamma. Numerical check in `scratch/chk_examples.py` passed.

File `Anchors/example_poset_edges.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarUniversality.Frozen.Defs.gammaOf
public import Mathlib

/-!
# Section 1.4: plane bipolar posets counted by edges

`paper.txt:L795-815`, PDF p. 14.  `q_e` is the unique solution in `(0,1)` of `q_e⁴ = (1-q_e)³`; `ω^e_{a,b} = q_e^{a+b} 1_{a ≥ 2, b ≥ 2}`; `ν_e(1,-1) = c_e = 1/(2-q_e)`, `ν_e(-x,y) = c_e q_e^{x+y+2}` for `x, y ≥ 1`; `ρ_e = -(2-q_e)/2` and `γ_e = ((4/π) arccos((2-q_e)/2))^{1/2}`.
Formalized as: there is a `Weights` structure (i.e. weights satisfying (1.3)-(1.5), with some `η > 0`) whose `ω` is the displayed
one and whose step law `ν` (`Weights.nuMass`: `ν(1,-1) = nuMass east`, `ν(-x,y) = nuMass (face x y)`) and parameters
`ρ` (`Weights.rho`, (1.9)) and `γ` (`gammaOf`, (1.10)) are the stated ones.  Steps not listed have `ν`-mass `0` (they have no weight).
This is the §1.4 batch of ruling R1 (the [BGSP26] forward references are out of scope); the numerical approximations in the text are not stated.
The claim "`q_e` is the unique solution in `(0,1)`" is the first conjunct (`∃!`).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann
open scoped NNReal ENNReal

/-- §1.4, plane bipolar posets counted by edges: `q_e ∈ (0,1)` is unique with `q_e⁴ = (1-q_e)³`, and for it
`ω^e_{a,b} = q_e^{a+b} 1_{a ≥ 2, b ≥ 2}` gives `ν_e(1,-1) = 1/(2-q_e)`, `ν_e(-x,y) = q_e^{x+y+2}/(2-q_e)` if `x, y ≥ 1`
(else `0`), `ρ_e = -(2-q_e)/2`, `γ_e = ((4/π) arccos((2-q_e)/2))^{1/2}`. -/
theorem example_poset_edges :
    (∃! q : ℝ, 0 < q ∧ q < 1 ∧ q ^ 4 = (1 - q) ^ 3) ∧
    ∀ q : ℝ, 0 < q → q < 1 → q ^ 4 = (1 - q) ^ 3 →
      ∃ W : Weights,
        (∀ a b : ℕ+, W.ω a b =
          if 2 ≤ (a : ℕ) ∧ 2 ≤ (b : ℕ) then Real.toNNReal (q ^ ((a : ℕ) + (b : ℕ))) else 0) ∧
        W.nuMass Step.east = ENNReal.ofReal (1 / (2 - q)) ∧
        (∀ x y : ℕ, W.nuMass (Step.face x y) =
          if 1 ≤ x ∧ 1 ≤ y then ENNReal.ofReal (1 / (2 - q) * q ^ (x + y + 2)) else 0) ∧
        W.rho = -((2 - q) / 2) ∧
        gammaOf W = Real.sqrt (4 / Real.pi * Real.arccos ((2 - q) / 2)) := by
  sorry

end BipolarUniversality
```

### `example_poset_vertices` - NEEDS APPROVAL

- Source: Section 1.4 example (R1)
- Faithfulness note: Existence of a `Weights` with the stated nu, rho, gamma. Numerical check in `scratch/chk_examples.py` passed.

File `Anchors/example_poset_vertices.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarUniversality.Frozen.Defs.gammaOf
public import Mathlib

/-!
# Section 1.4: plane bipolar posets counted by vertices and plane permutations

`paper.txt:L816-877`, PDF pp. 14-15.  `q_v := (3-√5)/2` and `ω^v_{a,b} = q_v^{a+b-2}/(1-q_v) 1_{a ≥ 2, b ≥ 2}`; `ν_v(1,-1) = 1-q_v`, `ν_v(-x,y) = q_v^{x+y}` for `x, y ≥ 1`; `ρ_v = -(2-q_v)/2 = -(1+√5)/4 = -cos(π/5)` and `γ_v = 2/√5`.
Formalized as: there is a `Weights` structure (i.e. weights satisfying (1.3)-(1.5), with some `η > 0`) whose `ω` is the displayed
one and whose step law `ν` (`Weights.nuMass`: `ν(1,-1) = nuMass east`, `ν(-x,y) = nuMass (face x y)`) and parameters
`ρ` (`Weights.rho`, (1.9)) and `γ` (`gammaOf`, (1.10)) are the stated ones.  Steps not listed have `ν`-mass `0` (they have no weight).
This is the §1.4 batch of ruling R1 (the [BGSP26] forward references are out of scope); the numerical approximations in the text are not stated.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann
open scoped NNReal ENNReal

/-- §1.4, plane bipolar posets counted by vertices: with `q_v = (3-√5)/2`, `ω^v_{a,b} = q_v^{a+b-2}/(1-q_v) 1_{a ≥ 2, b ≥ 2}` gives
`ν_v(1,-1) = 1-q_v`, `ν_v(-x,y) = q_v^{x+y}` if `x, y ≥ 1` (else `0`), `ρ_v = -(2-q_v)/2 = -(1+√5)/4 = -cos(π/5)`, `γ_v = 2/√5`. -/
theorem example_poset_vertices :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b =
        if 2 ≤ (a : ℕ) ∧ 2 ≤ (b : ℕ) then
          Real.toNNReal ((3 - Real.sqrt 5) / 2) ^ ((a : ℕ) + (b : ℕ) - 2) / Real.toNNReal (1 - (3 - Real.sqrt 5) / 2)
        else 0) ∧
      W.nuMass Step.east = ENNReal.ofReal (1 - (3 - Real.sqrt 5) / 2) ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) =
        if 1 ≤ x ∧ 1 ≤ y then ENNReal.ofReal (((3 - Real.sqrt 5) / 2) ^ (x + y)) else 0) ∧
      W.rho = -((2 - (3 - Real.sqrt 5) / 2) / 2) ∧ W.rho = -((1 + Real.sqrt 5) / 4) ∧
      W.rho = -Real.cos (Real.pi / 5) ∧ gammaOf W = 2 / Real.sqrt 5 := by
  sorry

end BipolarUniversality
```

### `example_schnyder` - NEEDS APPROVAL

- Source: Section 1.4 example (R1)
- Faithfulness note: Existence of a `Weights` with the stated nu, rho, gamma. Numerical check in `scratch/chk_examples.py` passed.

File `Anchors/example_schnyder.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarUniversality.Frozen.Defs.gammaOf
public import Mathlib

/-!
# Section 1.4: Schnyder-wood decorated maps

`paper.txt:L729-748`, PDF pp. 12-13, (1.24).  `ω_{a,b} = 2^{-a} 1_{b=2}`, `a, b ≥ 1`: `ν(1,-1) = 1/2`, `ν(-1,y) = 2^{-y-2}` for `y ≥ 0`, `ρ = -1/√2` and `γ = 1`.
Formalized as: there is a `Weights` structure (i.e. weights satisfying (1.3)-(1.5), with some `η > 0`) whose `ω` is the displayed
one and whose step law `ν` (`Weights.nuMass`: `ν(1,-1) = nuMass east`, `ν(-x,y) = nuMass (face x y)`) and parameters
`ρ` (`Weights.rho`, (1.9)) and `γ` (`gammaOf`, (1.10)) are the stated ones.  Steps not listed have `ν`-mass `0` (they have no weight).
This is the §1.4 batch of ruling R1 (the [BGSP26] forward references are out of scope); the numerical approximations in the text are not stated.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann
open scoped NNReal ENNReal

/-- §1.4, Schnyder-wood decorated maps (1.24): `ω_{a,b} = 2^{-a} 1_{b=2}`; `ν(1,-1) = 1/2`, `ν(-1,y) = 2^{-y-2}` (and `ν(-x,y) = 0`
for `x ≠ 1`), `ρ = -1/√2`, `γ = 1`. -/
theorem example_schnyder :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b = if b = 2 then (1 / 2 : ℝ≥0) ^ (a : ℕ) else 0) ∧
      W.nuMass Step.east = 1 / 2 ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) = if x = 1 then (1 / 2 : ℝ≥0∞) ^ (y + 2) else 0) ∧
      W.rho = -(1 / Real.sqrt 2) ∧ gammaOf W = 1 := by
  sorry

end BipolarUniversality
```

### `example_strong_baxter` - NEEDS APPROVAL

- Source: Section 1.4 example (R1)
- Faithfulness note: Existence of a `Weights` with the stated nu, rho, gamma. Numerical check in `scratch/chk_examples.py` passed.

File `Anchors/example_strong_baxter.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarUniversality.Frozen.Defs.gammaOf
public import Mathlib

/-!
# Section 1.4: bipolar-oriented maps corresponding to strong Baxter permutations

`paper.txt:L749-777`, PDF p. 13.  `ω_{a,b} = q^{a+b} 1_{{a=1} ∪ {b=1}}` where `q ∈ (0,1)` is the unique solution of `q³ = (1-q)²`; `c = (1-q)/(1-q+q²+q³)`, `ν(1,-1) = c`, `ν(0,0) = c q²`, `ν(-x,0) = c q^{x+2}` for `x ≥ 1`, `ν(0,y) = c q^{y+2}` for `y ≥ 1`; `ρ = -(1-q)/2` and `γ = ((4/π) arccos((1-q)/2))^{1/2}`.
Formalized as: there is a `Weights` structure (i.e. weights satisfying (1.3)-(1.5), with some `η > 0`) whose `ω` is the displayed
one and whose step law `ν` (`Weights.nuMass`: `ν(1,-1) = nuMass east`, `ν(-x,y) = nuMass (face x y)`) and parameters
`ρ` (`Weights.rho`, (1.9)) and `γ` (`gammaOf`, (1.10)) are the stated ones.  Steps not listed have `ν`-mass `0` (they have no weight).
This is the §1.4 batch of ruling R1 (the [BGSP26] forward references are out of scope); the numerical approximations in the text are not stated.
The claim "`q` is the unique solution in `(0,1)`" is the first conjunct (`∃!`); the second conjunct is about any such `q`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann
open scoped NNReal ENNReal

/-- §1.4, strong Baxter: `q ∈ (0,1)` is unique with `q³ = (1-q)²`, and for it `ω_{a,b} = q^{a+b} 1_{a=1 ∨ b=1}` gives
`ν(1,-1) = c = (1-q)/(1-q+q²+q³)`, `ν(-x,y) = c q^{x+y+2}` if `x = 0 ∨ y = 0` (else `0`), `ρ = -(1-q)/2`,
`γ = ((4/π) arccos((1-q)/2))^{1/2}`. -/
theorem example_strong_baxter :
    (∃! q : ℝ, 0 < q ∧ q < 1 ∧ q ^ 3 = (1 - q) ^ 2) ∧
    ∀ q : ℝ, 0 < q → q < 1 → q ^ 3 = (1 - q) ^ 2 →
      ∃ W : Weights,
        (∀ a b : ℕ+, W.ω a b =
          if a = 1 ∨ b = 1 then Real.toNNReal (q ^ ((a : ℕ) + (b : ℕ))) else 0) ∧
        W.nuMass Step.east = ENNReal.ofReal ((1 - q) / (1 - q + q ^ 2 + q ^ 3)) ∧
        (∀ x y : ℕ, W.nuMass (Step.face x y) =
          if x = 0 ∨ y = 0 then ENNReal.ofReal ((1 - q) / (1 - q + q ^ 2 + q ^ 3) * q ^ (x + y + 2)) else 0) ∧
        W.rho = -((1 - q) / 2) ∧
        gammaOf W = Real.sqrt (4 / Real.pi * Real.arccos ((1 - q) / 2)) := by
  sorry

end BipolarUniversality
```

### `example_triangulation` - NEEDS APPROVAL

- Source: Section 1.4 example (R1)
- Faithfulness note: Existence of a `Weights` with the stated nu, rho, gamma. Numerical check in `scratch/chk_examples.py` passed.

File `Anchors/example_triangulation.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarUniversality.Frozen.Defs.gammaOf
public import Mathlib

/-!
# Section 1.4: uniform bipolar-oriented triangulations (also the non-vacuity example for `Weights`)

`paper.txt:L664-690`, PDF p. 12.  `ω_{1,2} = ω_{2,1} = 1` and `ω_{a,b} = 0` otherwise: `ν(1,-1) = ν(-1,0) = ν(0,1) = 1/3`, `ρ = -1/2` and `γ = √(4/3)`.
Formalized as: there is a `Weights` structure (i.e. weights satisfying (1.3)-(1.5), with some `η > 0`) whose `ω` is the displayed
one and whose step law `ν` (`Weights.nuMass`: `ν(1,-1) = nuMass east`, `ν(-x,y) = nuMass (face x y)`) and parameters
`ρ` (`Weights.rho`, (1.9)) and `γ` (`gammaOf`, (1.10)) are the stated ones.  Steps not listed have `ν`-mass `0` (they have no weight).
This is the §1.4 batch of ruling R1 (the [BGSP26] forward references are out of scope); the numerical approximations in the text are not stated.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann
open scoped NNReal ENNReal

/-- §1.4, uniform bipolar-oriented triangulations: `ω_{1,2} = ω_{2,1} = 1`, all other `ω_{a,b} = 0`; `ν(1,-1) = ν(-1,0) = ν(0,1) = 1/3`,
`ρ = -1/2`, `γ = √(4/3)`. This is also a witness that `Weights` is inhabited. -/
theorem example_triangulation :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b = if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 1 else 0) ∧
      W.nuMass Step.east = 1 / 3 ∧ W.nuMass (Step.face 1 0) = 1 / 3 ∧ W.nuMass (Step.face 0 1) = 1 / 3 ∧
      (∀ x y : ℕ, (x, y) ≠ (1, 0) → (x, y) ≠ (0, 1) → W.nuMass (Step.face x y) = 0) ∧
      W.rho = -1 / 2 ∧ gammaOf W = Real.sqrt (4 / 3) := by
  sorry

end BipolarUniversality
```

### `lemma_3_5` - NEEDS APPROVAL

- Source: Lemma 3.5, (3.5)
- Faithfulness note: Bijection conjunct plus law (3.5). `FacesIn` quantifies over all representatives; J is a `Set Step` containing east; the constant C is `exists >= 0`.

File `Anchors/lemma_3_5.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.Weights
public import BipolarBusemann.Frozen.Walk.Step
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Walk.walkPrefix
public import BipolarBusemann.Frozen.Maps.Mnlr
public import BipolarBusemann.Frozen.Maps.Rep
public import BipolarBusemann.Frozen.Maps.isoSetoid
public import BipolarBusemann.Frozen.KMSW.ConeWalk
public import BipolarBusemann.Frozen.KMSW.coneEvent
public import BipolarBusemann.Frozen.KMSW.KReps
public import BipolarBusemann.Frozen.KMSW.runSteps
public import BipolarUniversality.Frozen.Defs.FacesIn
public import BipolarUniversality.Frozen.Defs.weightRepJ
public import Mathlib

/-!
# Lemma 3.5 (KMSW bijection and law of the encoded map, for walks with steps in a subset `𝒥`)

`paper.txt:L1526-1553`, PDF p. 26 (Lemma 3.5, [KMSW19, Theorem 2], [BGW26a, Theorem 2.5 and Corollary 2.6]).  Let `𝒥 ⊆ 𝓘` contain the step `(1,-1)` (`Step.east`) and let `ℓ, r, n ≥ 1`.
(1) The KMSW procedure restricts to a bijection between (a) walks with increments in `𝒥` that start at `(0,0)`, end at `(ℓ-1,-r+1)`, have `n-1` steps and stay in `[0,∞) × [-r+1,∞)` (`ConeWalk n ℓ r` with all steps in `𝒥`), and (b) bipolar-oriented maps with `n` edges, `ℓ` left and `r` right boundary edges, whose non-external faces all have types `(y+1,-x+1)` with `(x,y) ∈ 𝒥 \ {(1,-1)}` (`FacesIn 𝒥`).
(2) If the walk `Z|[0,n-1]` with i.i.d. steps of law `ν`, conditioned on all increments lying in `𝒥`, on ending at `(ℓ-1,-r+1)` and on staying in the cone, is an event of positive probability, then the image `M_n` of `Z` under the KMSW procedure has law (3.5): `P(M_n = 𝔪) = (C^𝒥_{n,ℓ,r})⁻¹ ∏_{(x,y) ∈ 𝒥 \ {(1,-1)}} (ω_{y+1,-x+1})^{f_{y+1,-x+1}(𝔪)}` for every map `𝔪` as in (1)(b), for a normalizing constant `C^𝒥_{n,ℓ,r} > 0`.
The two conjuncts share only the data `(𝒥, n, ℓ, r)` (no shared witness).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory

/-- Lemma 3.5. For `𝒥 ∋ (1,-1)` and `n, ℓ, r ≥ 1`: (1) the KMSW procedure restricts to a bijection between the cone walks
with all steps in `𝒥` and the classes of `M_{n,ℓ,r}` with only `𝒥`-faces; (2) if the conditioning event (all steps in `𝒥`, end
point, cone) has positive probability, the image of the walk under the KMSW procedure has the law (3.5) for some
normalizing constant `C > 0`. -/
theorem lemma_3_5 (W : Weights) (𝒥 : Set Step) (h𝒥 : Step.east ∈ 𝒥) (n ℓ r : ℕ)
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) :
    ((∀ w : ConeWalk n ℓ r, (∀ s ∈ w.1, s ∈ 𝒥) →
        ∃! c : Mnlr n ℓ r, KReps (runSteps w.1) c ∧ FacesIn 𝒥 c) ∧
      (∀ c : Mnlr n ℓ r, FacesIn 𝒥 c →
        ∃! w : ConeWalk n ℓ r, (∀ s ∈ w.1, s ∈ 𝒥) ∧ KReps (runSteps w.1) c)) ∧
    (0 < W.lawZ (coneEvent n ℓ r ∩ {ξ | ∀ j : ℤ, 1 ≤ j → j ≤ (n : ℤ) - 1 → ξ j ∈ 𝒥}) →
      ∃ C : NNReal, 0 < C ∧ ∀ M : Rep n ℓ r, FacesIn 𝒥 (Quotient.mk (isoSetoid n ℓ r) M) →
        ProbabilityTheory.cond W.lawZ
            (coneEvent n ℓ r ∩ {ξ | ∀ j : ℤ, 1 ≤ j → j ≤ (n : ℤ) - 1 → ξ j ∈ 𝒥})
            {ξ | KReps (runSteps (walkPrefix ξ (n - 1))) (Quotient.mk (isoSetoid n ℓ r) M)} =
          (C : ENNReal)⁻¹ * (weightRepJ W.ω 𝒥 M : ENNReal)) := by
  sorry

end BipolarUniversality
```

### `prop_1_5` - AUTO

- Source: paper.txt:L389-403, PDF pp. 7-8
- Faithfulness note: Re-export of `BipolarBusemann.thm_1_6` (the dependency numbers it 1.6; ours is Prop. 1.5). re-export of the sealed dependency anchor; statement identical (checked by `Checks/ReexportProofs.lean`, proof is `exact`). Includes the dependency`s measurable-version conjunct.

File `Anchors/prop_1_5.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong


/-!
# Proposition 1.5 (existence and uniqueness of the Busemann function of `M_{0,∞}`)

`paper.txt:L389-403`, PDF pp. 7-8 (re-export of [BGW26a, Theorem 1.6], the sealed `BipolarBusemann.thm_1_6`).  Almost surely the Busemann function `𝒳 : ℤ → ℤ` of `M_{0,∞}` along the boundary vertices `{x_k}_{k ∈ ℤ}` (Definition 4.1 / (1.12)) exists, and it has a measurable version.  The second conjunct strengthens the printed statement exactly as in the dependency (the paper takes a measurable version for granted).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 1.5 (`paper.txt:L389-403`; re-export of `BipolarBusemann.thm_1_6`): for `XDP ∈ {LDP, SDP}`, almost surely the
Busemann function of `M_{0,∞}` along `{x_k}_{k ∈ ℤ}` exists, and it has a measurable version. -/
theorem prop_1_5 (W : Weights) (xdp : XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, BusemannExistsAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))) ∧
    ∃ X : (ℤ → Step) → ℤ → ℤ, Measurable X ∧
      ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => X ξ k.1) := by
  sorry

end BipolarUniversality
```

### `prop_1_7_i` - AUTO

- Source: paper.txt:L434-447, PDF pp. 8-9
- Faithfulness note: re-export of the sealed dependency anchor; statement identical (checked by `Checks/ReexportProofs.lean`, proof is `exact`).

File `Anchors/prop_1_7_i.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong

/-!
# Proposition 1.7 (i): independent increments

`paper.txt:L434-447`, PDF pp. 8-9 (re-export of [BGW26a, Theorem 1.7], the sealed `BipolarBusemann.thm_1_7_i`).  For every measurable version `X` of the Busemann function of Proposition 1.5, the increments `{𝒳(k) - 𝒳(k-1)}_{k ∈ ℤ}` are independent.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 1.7 (i) ([BGW26a, Theorem 1.7 (i)]): independent increments. -/
theorem prop_1_7_i (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    iIndepFun (fun (k : ℤ) (ξ : ℤ → Step) => X ξ k - X ξ (k - 1)) W.lawZ := by
  sorry

end BipolarUniversality
```

### `prop_1_7_ii` - AUTO

- Source: paper.txt:L434-447
- Faithfulness note: re-export of the sealed dependency anchor; statement identical (checked by `Checks/ReexportProofs.lean`, proof is `exact`).

File `Anchors/prop_1_7_ii.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong

/-!
# Proposition 1.7 (ii): stationary increments

`paper.txt:L434-447`, PDF pp. 8-9 (re-export of [BGW26a, Theorem 1.7], the sealed `BipolarBusemann.thm_1_7_ii`).  The increments `{𝒳(k) - 𝒳(k-1)}_{k ≥ 1}` all have the same distribution, and the increments `{𝒳(k) - 𝒳(k-1)}_{k ≤ 0}` all have the same distribution.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 1.7 (ii) ([BGW26a, Theorem 1.7 (ii)]): stationary increments for `k ≥ 1` and for `k ≤ 0`. -/
theorem prop_1_7_ii (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    (∀ k : ℤ, 1 ≤ k → IdentDistrib (fun ξ => X ξ k - X ξ (k - 1)) (fun ξ => X ξ 1 - X ξ 0) W.lawZ W.lawZ) ∧
    (∀ k : ℤ, k ≤ 0 → IdentDistrib (fun ξ => X ξ k - X ξ (k - 1)) (fun ξ => X ξ 0 - X ξ (-1)) W.lawZ W.lawZ) := by
  sorry

end BipolarUniversality
```

### `prop_1_7_iii` - AUTO

- Source: paper.txt:L434-447
- Faithfulness note: re-export of the sealed dependency anchor; statement identical (checked by `Checks/ReexportProofs.lean`, proof is `exact`).

File `Anchors/prop_1_7_iii.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong

/-!
# Proposition 1.7 (iii): bounds on the increments for `k ≥ 1`

`paper.txt:L434-447`, PDF pp. 8-9 (re-export of [BGW26a, Theorem 1.7], the sealed `BipolarBusemann.thm_1_7_iii`).  In the LDP case `𝒳(k) - 𝒳(k-1) ≤ -1` for `k ≥ 1`; in the SDP case `𝒳(k) - 𝒳(k-1) ≥ -1` for `k ≥ 1` (almost surely).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 1.7 (iii) ([BGW26a, Theorem 1.7 (iii)]): almost surely, for all `k ≥ 1`, the LDP increment is `≤ -1`
and the SDP increment is `≥ -1`. -/
theorem prop_1_7_iii (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℤ, 1 ≤ k →
      (xdp = XDPKind.ldp → X ξ k - X ξ (k - 1) ≤ -1) ∧ (xdp = XDPKind.sdp → -1 ≤ X ξ k - X ξ (k - 1)) := by
  sorry

end BipolarUniversality
```

### `prop_1_7_iv` - AUTO

- Source: paper.txt:L434-447
- Faithfulness note: re-export of the sealed dependency anchor; statement identical (checked by `Checks/ReexportProofs.lean`, proof is `exact`).

File `Anchors/prop_1_7_iv.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong

/-!
# Proposition 1.7 (iv): non-trivial support

`paper.txt:L434-447`, PDF pp. 8-9 (re-export of [BGW26a, Theorem 1.7], the sealed `BipolarBusemann.thm_1_7_iv`).  The support of `𝒳(1)` is not a singleton.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 1.7 (iv) ([BGW26a, Theorem 1.7 (iv)]): the support of the law of `𝒳(1)` is not a singleton. -/
theorem prop_1_7_iv (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1)) :
    ¬ ∃ c : ℤ, (W.lawZ.map fun ξ => X ξ 1).support = {c} := by
  sorry

end BipolarUniversality
```

### `prop_2_1` - NEEDS APPROVAL

- Source: Prop. 2.1
- Faithfulness note: `exists c > 0`, Psi - (1 -+ c y^{d/2}) is o(1) as y -> 0+, with `laplacePsi`.

File `Anchors/prop_2_1.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaL
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaR
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dL
public import BipolarUniversality.Frozen.Defs.dS
public import Mathlib
public import BipolarUniversality.Frozen.Defs.laplacePsi
public import BipolarUniversality.Frozen.Defs.laplacePhi

/-!
# Proposition 2.1 (Laplace expansions for the LDP case)

`paper.txt:L1081-1090`, PDF p. 18 (Proposition 2.1, (2.1)-(2.3)).  There is `c_ℓ ∈ ℝ_{>0}` such that `Ψ(y) = 1 - c_ℓ y^{d_L/2} (1 + o(1))` (2.2) and `Φ(y) = 1 - (σ_R/σ_L) c_ℓ y^{d_L/2} (1 + o(1))` (2.3) as `y ↓ 0`, where `Ψ(y) = G(iy)`, `Φ(y) = H(iy)` are the Laplace transforms of the LDP increments `𝒳(1) - 𝒳(0)` and `𝒴(1) - 𝒴(0)` (`laplacePsi`, `laplacePhi`).
Formalized as `Ψ(y) - (1 - c_ℓ y^{d_L/2}) = o(y^{d_L/2})` as `y ↓ 0` (equivalent to `1 - c_ℓ y^{d_L/2}(1 + o(1))` since `c_ℓ ≠ 0`).  One anchor, the constant `c_ℓ` is shared by (2.2) and (2.3).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory Filter Asymptotics
open scoped Topology

/-- Proposition 2.1: for measurable versions `X` (along `{x_k}`) and `Y` (along `{y_k}`) of the LDP Busemann functions, there is
`c_ℓ > 0` with (2.2) and (2.3). -/
theorem prop_2_1 (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∃ cℓ : ℝ, 0 < cℓ ∧
      ((fun y : ℝ => laplacePsi W XDPKind.ldp X y -
          (1 - ((cℓ * y ^ (dL (gammaOf W) / 2) : ℝ) : ℂ))) =o[𝓝[>] 0] fun y : ℝ => y ^ (dL (gammaOf W) / 2)) ∧
      ((fun y : ℝ => laplacePhi W XDPKind.ldp Y y -
          (1 - (((W.sigmaR / W.sigmaL) * cℓ * y ^ (dL (gammaOf W) / 2) : ℝ) : ℂ))) =o[𝓝[>] 0]
        fun y : ℝ => y ^ (dL (gammaOf W) / 2)) := by
  sorry

end BipolarUniversality
```

### `prop_2_3` - NEEDS APPROVAL

- Source: Prop. 2.3
- Faithfulness note: Same for Phi, using sigma_R/sigma_L.

File `Anchors/prop_2_3.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaL
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaR
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dL
public import BipolarUniversality.Frozen.Defs.dS
public import Mathlib
public import BipolarUniversality.Frozen.Defs.laplacePsi
public import BipolarUniversality.Frozen.Defs.laplacePhi

/-!
# Proposition 2.3 (Laplace expansions for the SDP case)

`paper.txt:L1120-1129`, PDF p. 19 (Proposition 2.3, (2.4)-(2.7)).  There is `c_s ∈ ℝ_{>0}` such that `Ψ(y) = 1 + c_s y^{d_S/2} + o(y^{d_S/2})` (2.6) and `Φ(y) = 1 + (σ_R/σ_L) c_s y^{d_S/2} + o(y^{d_S/2})` (2.7) as `y ↓ 0`, where `Ψ(y) = G(iy)`, `Φ(y) = H(iy)` are the Laplace transforms of the SDP increments `𝒳(1) - 𝒳(0)` and `𝒴(1) - 𝒴(0)`.  One anchor, the constant `c_s` is shared by (2.6) and (2.7).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory Filter Asymptotics
open scoped Topology

/-- Proposition 2.3: for measurable versions `X` (along `{x_k}`) and `Y` (along `{y_k}`) of the SDP Busemann functions, there is
`c_s > 0` with (2.6) and (2.7). -/
theorem prop_2_3 (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∃ cs : ℝ, 0 < cs ∧
      ((fun y : ℝ => laplacePsi W XDPKind.sdp X y -
          (1 + ((cs * y ^ (dS (gammaOf W) / 2) : ℝ) : ℂ))) =o[𝓝[>] 0] fun y : ℝ => y ^ (dS (gammaOf W) / 2)) ∧
      ((fun y : ℝ => laplacePhi W XDPKind.sdp Y y -
          (1 + (((W.sigmaR / W.sigmaL) * cs * y ^ (dS (gammaOf W) / 2) : ℝ) : ℂ))) =o[𝓝[>] 0]
        fun y : ℝ => y ^ (dS (gammaOf W) / 2)) := by
  sorry

end BipolarUniversality
```

### `prop_4_2_exists_y` - AUTO

- Source: paper.txt (Prop. 4.2), PDF pp. 8-9, 24
- Faithfulness note: re-export of the sealed dependency anchor; statement identical (checked by `Checks/ReexportProofs.lean`, proof is `exact`) (dependency `prop_1_8_exists_y`).

File `Anchors/prop_4_2_exists_y.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong

/-!
# Proposition 4.2, existence of the Busemann function `𝒴`

`paper.txt:L1615-1676`, PDF pp. 27-28 (re-export of [BGW26a, Proposition 1.8], the sealed `BipolarBusemann.prop_1_8_exists_y`).  Almost surely the vertices `y_k`, `k ≥ 0`, of the leftmost directed path `β_0^V` exist and the Busemann function `𝒴 : ℤ≥0 → ℤ` of `M_{0,∞}` along `{y_k}_{k ≥ 0}` exists in the sense of Definition 4.1 (`K = ℤ≥0`); moreover it has a measurable version (strengthening of the printed statement, as in the dependency).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.2, existence part: almost surely the Busemann function `𝒴` of `M_{0,∞}` along `{y_k}_{k ≥ 0}` exists
(Definition 4.1 with `K = ℤ≥0`), and it has a measurable version. -/
theorem prop_4_2_exists_y (W : Weights) (xdp : XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, BusemannExistsAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat)) ∧
    ∃ Y : (ℤ → Step) → ℕ → ℤ, Measurable Y ∧
      ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
        (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat) := by
  sorry

end BipolarUniversality
```

### `prop_4_2_exists_z` - AUTO

- Source: Prop. 4.2 (Z)
- Faithfulness note: re-export of the sealed dependency anchor; statement identical (checked by `Checks/ReexportProofs.lean`, proof is `exact`).

File `Anchors/prop_4_2_exists_z.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong

/-!
# Proposition 4.2, existence of the Busemann function `𝒴_{-1}`

`paper.txt:L1615-1676`, PDF pp. 27-28 (re-export of [BGW26a, Proposition 1.8], the sealed `BipolarBusemann.prop_1_8_exists_z`).  Almost surely the vertices `z_k`, `k ≥ 0`, of the leftmost directed path `β_{-1}^V` from `x_{-1}` exist and the Busemann function `𝒴_{-1} : ℤ≥0 → ℤ` of `M_{0,∞}` along `{z_k}_{k ≥ 0}` exists in the sense of Definition 4.1; moreover it has a measurable version (strengthening of the printed statement, as in the dependency).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.2, existence part for `𝒴_{-1}`: almost surely the Busemann function of `M_{0,∞}` along `{z_k}_{k ≥ 0}`
exists (Definition 4.1 with `K = ℤ≥0`), and it has a measurable version. -/
theorem prop_4_2_exists_z (W : Weights) (xdp : XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, BusemannExistsAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat)) ∧
    ∃ Y₁ : (ℤ → Step) → ℕ → ℤ, Measurable Y₁ ∧
      ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
        (fun k => zVtx (shiftSeq ξ 0) k.toNat) (fun k => Y₁ ξ k.1.toNat) := by
  sorry

end BipolarUniversality
```

### `prop_4_2_i` - AUTO

- Source: Prop. 4.2 (i)
- Faithfulness note: re-export of the sealed dependency anchor; statement identical (checked by `Checks/ReexportProofs.lean`, proof is `exact`).

File `Anchors/prop_4_2_i.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong

/-!
# Proposition 4.2 (i): independent increments of `𝒴`

`paper.txt:L1615-1676`, PDF pp. 27-28 (re-export of [BGW26a, Proposition 1.8], the sealed `BipolarBusemann.prop_1_8_i`).  The increments `{𝒴(k) - 𝒴(k-1)}_{k ≥ 1}` are independent.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.2 (i) ([BGW26a, Proposition 1.8 (i)]): the increments of `𝒴` are independent. -/
theorem prop_4_2_i (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    iIndepFun (fun (k : ℕ+) (ξ : ℤ → Step) => Y ξ k - Y ξ ((k : ℕ) - 1)) W.lawZ := by
  sorry

end BipolarUniversality
```

### `prop_4_2_ii` - AUTO

- Source: Prop. 4.2 (ii)
- Faithfulness note: re-export of the sealed dependency anchor; statement identical (checked by `Checks/ReexportProofs.lean`, proof is `exact`).

File `Anchors/prop_4_2_ii.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong

/-!
# Proposition 4.2 (ii): stationary increments of `𝒴`

`paper.txt:L1615-1676`, PDF pp. 27-28 (re-export of [BGW26a, Proposition 1.8], the sealed `BipolarBusemann.prop_1_8_ii`).  The increments `{𝒴(k) - 𝒴(k-1)}_{k ≥ 1}` all have the same distribution.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.2 (ii) ([BGW26a, Proposition 1.8 (ii)]): the increments of `𝒴` are identically distributed. -/
theorem prop_4_2_ii (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∀ k : ℕ+, IdentDistrib (fun ξ => Y ξ k - Y ξ ((k : ℕ) - 1)) (fun ξ => Y ξ 1 - Y ξ 0) W.lawZ W.lawZ := by
  sorry

end BipolarUniversality
```

### `prop_4_2_iii` - AUTO

- Source: Prop. 4.2 (iii)
- Faithfulness note: re-export of the sealed dependency anchor; statement identical (checked by `Checks/ReexportProofs.lean`, proof is `exact`).

File `Anchors/prop_4_2_iii.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong

/-!
# Proposition 4.2 (iii): bounds on the increments of `𝒴`

`paper.txt:L1615-1676`, PDF pp. 27-28 (re-export of [BGW26a, Proposition 1.8], the sealed `BipolarBusemann.prop_1_8_iii`).  In the LDP case `𝒴(k) - 𝒴(k-1) ≤ -1` for all `k ≥ 1`; in the SDP case `𝒴(k) - 𝒴(k-1) ≥ -1` for all `k ≥ 1` (almost surely).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.2 (iii) ([BGW26a, Proposition 1.8 (iii)]): almost surely, for all `k ≥ 1`, the LDP increment of `𝒴` is
`≤ -1` and the SDP increment is `≥ -1`. -/
theorem prop_4_2_iii (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k : ℕ+,
      (xdp = XDPKind.ldp → Y ξ k - Y ξ ((k : ℕ) - 1) ≤ -1) ∧ (xdp = XDPKind.sdp → -1 ≤ Y ξ k - Y ξ ((k : ℕ) - 1)) := by
  sorry

end BipolarUniversality
```

### `prop_4_2_iv` - AUTO

- Source: Prop. 4.2 (iv)
- Faithfulness note: re-export of the sealed dependency anchor; statement identical (checked by `Checks/ReexportProofs.lean`, proof is `exact`).

File `Anchors/prop_4_2_iv.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong

/-!
# Proposition 4.2 (iv): non-trivial support of `𝒴(1)`

`paper.txt:L1615-1676`, PDF pp. 27-28 (re-export of [BGW26a, Proposition 1.8], the sealed `BipolarBusemann.prop_1_8_iv`).  The support of `𝒴(1)` is not a singleton.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.2 (iv) ([BGW26a, Proposition 1.8 (iv)]): the support of the law of `𝒴(1)` is not a singleton. -/
theorem prop_4_2_iv (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ¬ ∃ c : ℤ, (W.lawZ.map fun ξ => Y ξ 1).support = {c} := by
  sorry

end BipolarUniversality
```

### `prop_4_2_law_z` - AUTO

- Source: Prop. 4.2 (law of Z)
- Faithfulness note: re-export of the sealed dependency anchor; statement identical (checked by `Checks/ReexportProofs.lean`, proof is `exact`).

File `Anchors/prop_4_2_law_z.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong

/-!
# Proposition 4.2, last claim: `𝒴_{-1} =ᵈ 𝒴`

`paper.txt:L1615-1676`, PDF pp. 27-28 (re-export of [BGW26a, Proposition 1.8], the sealed `BipolarBusemann.prop_1_8_law_z`).  Furthermore `𝒴_{-1}` has the same law as `𝒴` (equality in law as random elements of `ℤ≥0 → ℤ`).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.2, last claim ([BGW26a, Proposition 1.8]): for measurable versions `Y` of the Busemann function along
`{y_k}_{k ≥ 0}` and `Y₁` of the Busemann function `𝒴_{-1}` along `{z_k}_{k ≥ 0}`, `𝒴_{-1} =ᵈ 𝒴`. -/
theorem prop_4_2_law_z (W : Weights) (xdp : XDPKind)
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (Y₁ : (ℤ → Step) → ℕ → ℤ) (hY₁ : Measurable Y₁)
    (hBY₁ : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat) (fun k => Y₁ ξ k.1.toNat)) :
    IdentDistrib Y₁ Y W.lawZ W.lawZ := by
  sorry

end BipolarUniversality
```

### `prop_4_2_v` - AUTO

- Source: Prop. 4.2 (v)
- Faithfulness note: re-export of the sealed dependency anchor; statement identical (checked by `Checks/ReexportProofs.lean`, proof is `exact`).

File `Anchors/prop_4_2_v.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong

/-!
# Proposition 4.2 (v): independence of `𝒴` and `𝒳|_{[0,∞)}`

`paper.txt:L1615-1676`, PDF pp. 27-28 (re-export of [BGW26a, Proposition 1.8], the sealed `BipolarBusemann.prop_1_8_v`).  The Busemann function `𝒴` is independent of the Busemann function `𝒳|_{[0,∞)}` of Proposition 1.5.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.2 (v) ([BGW26a, Proposition 1.8 (v)]): `𝒴` is independent of `𝒳|_{[0,∞)}`. -/
theorem prop_4_2_v (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))
      (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    IndepFun (fun (ξ : ℤ → Step) (k : ℕ) => Y ξ k) (fun (ξ : ℤ → Step) (k : ℕ) => X ξ k) W.lawZ := by
  sorry

end BipolarUniversality
```

### `prop_4_3_ldp` - NEEDS APPROVAL

- Source: Prop. 4.3 (LDP)
- Faithfulness note: Added conjuncts G != 0, H != 0, Summable (needed to make the identity meaningful; r from AUTO-4).

File `Anchors/prop_4_3_ldp.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step_vec
public import BipolarUniversality.Frozen.Defs.charFunG
public import BipolarUniversality.Frozen.Defs.charFunH
public import BipolarUniversality.Frozen.Defs.EEvent
public import Mathlib

/-!
# Proposition 4.3 (functional equation, LDP case)

`paper.txt:L1677-1696`, PDF pp. 28-29 (Proposition 4.3, (4.5); the PDF carries the complex-conjugate bar on `G`, which the transcript `paper.txt` drops, ERRATA E-4).  Recall `ν` from (1.6).  There exists `r > 0` such that for `t ∈ (-r, r)`: `∑_{(i,j) ∈ 𝓘} ν(i,j) \overline{G}(t)^j H(t)^{-i} = 1` (4.5), where `G, H` are the LDP characteristic functions (4.1) of the increments `𝒳(1) - 𝒳(0)`, `𝒴(1) - 𝒴(0)`.
`(i,j)` ranges over the steps `Step`, with `Step.vec = (i,j)` (`east = (1,-1)`, `face x y = (-x,y)`); powers are integer powers in `ℂ`.
Conjuncts added for meaningfulness (strengthenings, not hypotheses): `G(t) ≠ 0`, `H(t) ≠ 0` for `|t| < r` (so that the negative powers are the paper's) and summability of the series (so that the `tsum` is the paper's convergent sum). The constant `r` depends on `Ω` and XDP only (and the chosen versions, which agree almost surely).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.3, (4.5) (LDP): there is `r > 0` such that for all real `t` with `|t| < r`, `G(t) ≠ 0 ≠ H(t)`, the series
`∑_{(i,j) ∈ 𝓘} ν(i,j) conj(G(t))^j H(t)^{-i}` converges, and its sum is `1`. -/
theorem prop_4_3_ldp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, t ∈ Set.Ioo (-r) r →
      charFunG W XDPKind.ldp X (t : ℂ) ≠ 0 ∧ charFunH W XDPKind.ldp Y (t : ℂ) ≠ 0 ∧
      Summable (fun st : Step => ((W.nuMass st).toReal : ℂ) *
        (starRingEnd ℂ (charFunG W XDPKind.ldp X (t : ℂ))) ^ st.vec.2 *
          (charFunH W XDPKind.ldp Y (t : ℂ)) ^ (-st.vec.1)) ∧
      ∑' st : Step, ((W.nuMass st).toReal : ℂ) *
        (starRingEnd ℂ (charFunG W XDPKind.ldp X (t : ℂ))) ^ st.vec.2 *
          (charFunH W XDPKind.ldp Y (t : ℂ)) ^ (-st.vec.1) = 1 := by
  sorry

end BipolarUniversality
```

### `prop_4_3_sdp` - NEEDS APPROVAL

- Source: Prop. 4.3 (SDP)
- Faithfulness note: Conjugate sits on H.

File `Anchors/prop_4_3_sdp.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step_vec
public import BipolarUniversality.Frozen.Defs.charFunG
public import BipolarUniversality.Frozen.Defs.charFunH
public import BipolarUniversality.Frozen.Defs.EEvent
public import Mathlib

/-!
# Proposition 4.3 (functional equation, SDP case)

`paper.txt:L1677-1696`, PDF pp. 28-29 (Proposition 4.3, (4.6); the PDF carries the complex-conjugate bar on `H`, which the transcript `paper.txt` drops, ERRATA E-4).  Recall `ν` from (1.6).  There exists `r > 0` such that for `t ∈ (-r, r)`: `∑_{(i,j) ∈ 𝓘} ν(i,j) G(t)^j \overline{H}(t)^{-i} = 1` (4.6), where `G, H` are the SDP characteristic functions (4.2) of the increments `𝒳(1) - 𝒳(0)`, `𝒴(1) - 𝒴(0)`.
Same conventions and same added (strengthening) conjuncts as `prop_4_3_ldp`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.3, (4.6) (SDP): there is `r > 0` such that for all real `t` with `|t| < r`, `G(t) ≠ 0 ≠ H(t)`, the series
`∑_{(i,j) ∈ 𝓘} ν(i,j) G(t)^j conj(H(t))^{-i}` converges, and its sum is `1`. -/
theorem prop_4_3_sdp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, t ∈ Set.Ioo (-r) r →
      charFunG W XDPKind.sdp X (t : ℂ) ≠ 0 ∧ charFunH W XDPKind.sdp Y (t : ℂ) ≠ 0 ∧
      Summable (fun st : Step => ((W.nuMass st).toReal : ℂ) *
        (charFunG W XDPKind.sdp X (t : ℂ)) ^ st.vec.2 *
          (starRingEnd ℂ (charFunH W XDPKind.sdp Y (t : ℂ))) ^ (-st.vec.1)) ∧
      ∑' st : Step, ((W.nuMass st).toReal : ℂ) *
        (charFunG W XDPKind.sdp X (t : ℂ)) ^ st.vec.2 *
          (starRingEnd ℂ (charFunH W XDPKind.sdp Y (t : ℂ))) ^ (-st.vec.1) = 1 := by
  sorry

end BipolarUniversality
```

### `prop_4_5` - NEEDS APPROVAL

- Source: Prop. 4.5
- Faithfulness note: Law of the event E_{k,i,j}.

File `Anchors/prop_4_5.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step_vec
public import BipolarUniversality.Frozen.Defs.charFunG
public import BipolarUniversality.Frozen.Defs.charFunH
public import BipolarUniversality.Frozen.Defs.EEvent
public import Mathlib

/-!
# Proposition 4.5 (probability of the events `E^k_{ij}`)

`paper.txt:L1719-1722`, PDF p. 29 (Proposition 4.5; events (4.8), `τ` (4.7)).  For all `i ≥ k ≥ 1` and `j ≥ 0`, `P(E^k_{ij}) = ν(-i,j) / ν(1,-1)`, for the walk `𝒵` with increments `ξ 1, ξ 2, …` (the KMSW encoding walk of `(M_{0,∞}, λ_0)`) under `W.lawZ`.  Values in `ℝ≥0∞` (`ν(1,-1) = c > 0`).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.5: `P(E^k_{ij}) = ν(-i,j) / ν(1,-1)` for all `i ≥ k ≥ 1`, `j ≥ 0`. -/
theorem prop_4_5 (W : Weights) (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i) :
    W.lawZ (EEvent k i j) = W.nuMass (Step.face i j) / W.nuMass Step.east := by
  sorry

end BipolarUniversality
```

### `prop_4_6` - NEEDS APPROVAL

- Source: Prop. 4.6
- Faithfulness note: Independence under the conditional law; "independent copies" via three IdentDistrib marginal laws.

File `Anchors/prop_4_6.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Walk.Step_vec
public import BipolarUniversality.Frozen.Defs.charFunG
public import BipolarUniversality.Frozen.Defs.charFunH
public import BipolarUniversality.Frozen.Defs.EEvent
public import Mathlib

/-!
# Proposition 4.6 (conditional independence of three Busemann increments)

`paper.txt:L1875-1906`, PDF pp. 31-32 (Proposition 4.6, (4.9), Figure 5).  Suppose `ν(-i,j) > 0`, so that `P(E^k_{ij}) > 0` (Proposition 4.5).  Conditioning on `E^k_{ij}`, the three random variables `I_{x_0,y_{i+1-k}} = 𝒴(0) - 𝒴(i+1-k)`, `I_{y_{i+1-k},x_{-1}} = 𝒴(i+1-k) - 𝒳(-1)`, `I_{z_0,z_1} = 𝒴_{-1}(0) - 𝒴_{-1}(1)` are jointly independent; moreover their conditional laws are those of `𝒴'(0) - 𝒴'(i+1-k)`, `𝒳'(j+1) - 𝒳'(0)`, `𝒴''(0) - 𝒴''(1)` for independent copies `𝒴', 𝒴''` of `𝒴` and `𝒳'` of `𝒳`, independent of all events `E^k_{ij}`.
Formalization (for measurable versions `X`, `Y`, `Y₁` of `𝒳`, `𝒴`, `𝒴_{-1}`): under `cond W.lawZ (E^k_{ij})` the three functions are jointly independent (`iIndepFun`), and each has the same law as the corresponding unconditional function under `W.lawZ`.  By the joint independence this is exactly "the conditional law is the product law of independent copies, independent of the events".
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.6. For `i ≥ k ≥ 1`, `j ≥ 0` with `ν(-i,j) > 0`, under `W.lawZ` conditioned on `E^k_{ij}` the increments
`𝒴(0) - 𝒴(i+1-k)`, `𝒴(i+1-k) - 𝒳(-1)`, `𝒴_{-1}(0) - 𝒴_{-1}(1)` are jointly independent and have the laws of
`𝒴'(0) - 𝒴'(i+1-k)`, `𝒳'(j+1) - 𝒳'(0)`, `𝒴''(0) - 𝒴''(1)` respectively (the unconditional laws of the same functions). -/
theorem prop_4_6 (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (Y₁ : (ℤ → Step) → ℕ → ℤ) (hY₁ : Measurable Y₁)
    (hBZ : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat) (fun k => Y₁ ξ k.1.toNat))
    (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i) (hν : 0 < W.nuMass (Step.face i j)) :
    iIndepFun ![fun ξ => Y ξ 0 - Y ξ (i + 1 - k), fun ξ => Y ξ (i + 1 - k) - X ξ (-1),
        fun ξ => Y₁ ξ 0 - Y₁ ξ 1] (cond W.lawZ (EEvent k i j)) ∧
    IdentDistrib (fun ξ => Y ξ 0 - Y ξ (i + 1 - k)) (fun ξ => Y ξ 0 - Y ξ (i + 1 - k))
      (cond W.lawZ (EEvent k i j)) W.lawZ ∧
    IdentDistrib (fun ξ => Y ξ (i + 1 - k) - X ξ (-1)) (fun ξ => X ξ (j + 1) - X ξ 0)
      (cond W.lawZ (EEvent k i j)) W.lawZ ∧
    IdentDistrib (fun ξ => Y₁ ξ 0 - Y₁ ξ 1) (fun ξ => Y ξ 0 - Y ξ 1)
      (cond W.lawZ (EEvent k i j)) W.lawZ := by
  sorry

end BipolarUniversality
```

### `prop_4_7` - AUTO

- Source: Prop. 4.7
- Faithfulness note: Re-export of the internal `Section4.lemma45` for the leftmost geodesic (`qSideMap true xdp`): a.s. isSome plus independence. The check `Checks/ReexportProofs.lean` derives it by projection from `lemma45` (imports `BipolarBusemann.Internal.Section4.Lemma45Done2`; the anchor itself imports only frozen files). Statement only for the leftmost geodesic with an a.s.-isSome conjunct (open question).

File `Anchors/prop_4_7.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Quadrant.qSideMap
public import BipolarBusemann.Frozen.Local.instMeasurableSpaceOptionLocalMap

/-!
# Proposition 4.7 (independence of the two sides of the leftmost geodesic)

`paper.txt:L1907-1911`, PDF p. 32 (re-export of [BGW26a, Proposition 3.7 and Lemma 4.5]: the sealed `BipolarBusemann.prop_3_7` for the quadrant and the internal `BipolarBusemann.Internal.Section4.lemma45` for `M_{0,∞}`).  For every `k ∈ ℤ`, with `P_{x_k}` the leftmost XDP geodesic in `M_{0,∞}` from `x_k` to `∞`, the submaps `M̌^L_{x_k,∞}` and `M̌^R_{x_k,∞}` of `M_{0,∞}` lying to the left and to the right of `P_{x_k}` (including the vertices and edges on `P_{x_k}`) are independent.  They are random rooted maps (points of `Option LocalMap`; `none` if undefined); the first conjunct (almost sure definedness) is the one of the dependency.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory

/-- Proposition 4.7 ([BGW26a, Proposition 3.7 and Lemma 4.5]): for every `k ∈ ℤ`, the submaps of `M_{0,∞}` to the left
(`side = true`) and to the right (`side = false`) of the leftmost (`left = true`) XDP geodesic from `x_k` to `∞` are almost
surely defined and independent. -/
theorem prop_4_7 (W : Weights) (xdp : XDPKind) (k : ℤ) :
    (∀ᵐ ξ ∂W.lawZ, (qSideMap true xdp true (shiftSeq ξ 0) k).isSome ∧
      (qSideMap true xdp false (shiftSeq ξ 0) k).isSome) ∧
    IndepFun (fun ξ => qSideMap true xdp true (shiftSeq ξ 0) k)
      (fun ξ => qSideMap true xdp false (shiftSeq ξ 0) k) W.lawZ := by
  sorry

end BipolarUniversality
```

### `prop_5_7_extension` - AUTO

- Source: Prop. 5.7(a); AUTO-2
- Faithfulness note: Copied from harmonic-design section 1.3; statement on the full r0 (strengthening).

File `Anchors/prop_5_7_extension.lean`:

```lean
module

public import BipolarUniversality.Frozen.Defs.halfDiskPunctured
public import BipolarUniversality.Frozen.Defs.halfDiskOpen
public import Mathlib

/-!
# Proposition 5.7 (a): continuous extension of a harmonic function on a half-disc to the origin

`paper.txt:L3004-L3028`, PDF p. 48 (Proposition 5.7, first conclusion; AUTO-2).  Hypotheses (i)-(iii) are the paper's:
(i) `S` harmonic on `D°` and continuous on `D⁺` (no continuity at `0` is assumed, footnote 20), (ii) `t ↦ S(t)` continuous
and bounded on `(-r₀, r₀)`, (iii) `S(z) = o(|z|⁻¹)` as `z ∈ D⁺ → 0`.  Conclusion: `S` extends continuously to
`D⁺ ∪ {0}`, here on the whole of the original `r₀` (this implies the paper's "after possibly shrinking `r₀`").
-/

@[expose] public section

namespace BipolarUniversality

open Complex Set Filter Asymptotics InnerProductSpace Topology MeasureTheory Metric

/-- Proposition 5.7 (a). -/
theorem prop_5_7_extension (r₀ : ℝ) (hr₀ : 0 < r₀) (S : ℂ → ℝ)
    (h1h : HarmonicOnNhd S (halfDiskOpen r₀))
    (h1c : ContinuousOn S (halfDiskPunctured r₀))
    (h2c : ContinuousOn (fun t : ℝ => S t) (Ioo (-r₀) r₀))
    (h2b : ∃ M : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ M)
    (h3 : S =o[𝓝[halfDiskPunctured r₀] 0] fun z : ℂ => ‖z‖⁻¹) :
    ContinuousOn S (insert 0 (halfDiskPunctured r₀)) := by
  sorry

end BipolarUniversality
```

### `prop_5_7_gradient` - AUTO

- Source: Prop. 5.7(b); AUTO-2
- Faithfulness note: Copied from harmonic-design section 1.3.

File `Anchors/prop_5_7_gradient.lean`:

```lean
module

public import BipolarUniversality.Frozen.Defs.halfDiskPunctured
public import BipolarUniversality.Frozen.Defs.halfDiskOpen
public import Mathlib

/-!
# Proposition 5.7 (b): gradient bound for a harmonic function on a half-disc

`paper.txt:L3004-L3028`, PDF p. 48 (Proposition 5.7, second conclusion, (5.26); AUTO-2).  Under (i)-(iii) of
Proposition 5.7 and (iv) `|S(t)| ≤ C |t|^ξ` on `(-r₀, r₀)` for some `ξ ∈ (0, 1)`, after possibly shrinking `r₀` there
is `C > 0` with `|∇S(iy)| ≤ C y^{ξ-1}` for `0 < y < r₀`.  The gradient `∇S` is the Euclidean gradient of the real function
`S` on `ℂ = ℝ²`.
-/

@[expose] public section

namespace BipolarUniversality

open Complex Set Filter Asymptotics InnerProductSpace Topology MeasureTheory Metric

/-- Proposition 5.7 (b). -/
theorem prop_5_7_gradient (r₀ : ℝ) (hr₀ : 0 < r₀) (S : ℂ → ℝ)
    (h1h : HarmonicOnNhd S (halfDiskOpen r₀))
    (h1c : ContinuousOn S (halfDiskPunctured r₀))
    (h2c : ContinuousOn (fun t : ℝ => S t) (Ioo (-r₀) r₀))
    (h2b : ∃ M : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ M)
    (h3 : S =o[𝓝[halfDiskPunctured r₀] 0] fun z : ℂ => ‖z‖⁻¹)
    (ξ : ℝ) (hξ : ξ ∈ Ioo (0 : ℝ) 1)
    (h4 : ∃ C : ℝ, ∀ t ∈ Ioo (-r₀) r₀, |S t| ≤ C * |t| ^ ξ) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ y : ℝ, 0 < y → y < r₁ → ‖gradient S (I * y)‖ ≤ C * y ^ (ξ - 1) := by
  sorry

end BipolarUniversality
```

### `thm_1_6_ldp` - NEEDS APPROVAL

- Source: Thm 1.6, LDP
- Faithfulness note: New statement: scaling limit of the Busemann function in local J1 on the whole line. Open questions: negative-time convention (right-continuous reversal as in DLQG1 `wholeLineGlueZero`), stable laws via characteristic exponent (`LevyPartitionLaw`), constants as `exists` (the paper gives them only up to scale), real k rather than integer k+1.

File `Anchors/thm_1_6_ldp.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dL
public import BipolarUniversality.Frozen.Defs.dS
public import BipolarUniversality.Frozen.Defs.skL
public import BipolarUniversality.Frozen.Defs.skS
public import BipolarUniversality.Frozen.Defs.IsStrictStableLaw
public import BipolarUniversality.Frozen.Defs.IsNegStableSubordinatorLaw
public import BipolarUniversality.Frozen.Defs.IsSpectrallyPositiveStableLaw
public import BipolarUniversality.Frozen.Defs.busemannScalingPath
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureLawZ
public import Mathlib

/-!
# Theorem 1.6, LDP case: scaling limit of the Busemann function

`paper.txt:L406-424`, PDF p. 8 (Theorem 1.6, first bullet; proof `paper.txt:L516-523`, PDF p. 9).  For `γ ∈ (0, √2)` and `ρ ∈ (-1, 0)` as in (1.9)-(1.10), as `k → ∞` the process `{k^{-2/d_L} 𝒳(⌊kt⌋)}_{t ∈ ℝ}` converges in law, in the local Skorokhod topology on `ℝ`, to a process `X : ℝ → ℝ` such that `-X|[0,∞)` is a `d_L/2`-stable subordinator and `X(-·)|[0,∞)` is a `d_L/2`-stable Lévy process with skewness `-sk_L`, independent of `X|[0,∞)`; all stable processes are strictly stable.
Conventions fixed by this statement (see `review/approvals/M2-surface-A.md`): "the local Skorokhod topology on ℝ" is the
DLQG1 whole-line càdlàg space `WholeLineCadlag` with its local `J₁` metric; the limit process `X` is described by the laws
`μR` of `X|[0,∞)` and `μL` of the right-continuous reversal `s ↦ X((-s)-)` of `X|(-∞,0]` (DLQG1 `wholeLineGlueZero`), which
are independent (product measure); stable laws are specified by the characteristic exponent (`IsStrictStableLaw`), the
scales are existentially quantified (the paper does not name them), `k → ∞` runs over real `k`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory Filter DirectedDistances.Probability
open scoped Topology

/-- Theorem 1.6 (LDP). For every measurable version `X` of the Busemann function of Proposition 1.5 (LDP), the rescaled
Busemann function `{k^{-2/d_L} X(⌊k t⌋)}_{t ∈ ℝ}` converges in law, as `k → ∞`, to the process glued at `0` from two
independent halves: `X|[0,∞)` of law `μR` (the negative of a `d_L/2`-stable subordinator) and the reversal of `X|(-∞,0]` of
law `μL` (a strictly `d_L/2`-stable Lévy process with skewness `-sk_L`), with `γ = gammaOf W`. -/
theorem thm_1_6_ldp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ (cR cL : ℝ) (μR μL : ProbabilityMeasure CadlagLocalZero),
      IsNegStableSubordinatorLaw (dL (gammaOf W) / 2) cR μR ∧
      IsStrictStableLaw (dL (gammaOf W) / 2) cL (-skL (gammaOf W)) μL ∧
      TendstoInDistribution
        (fun (k : ℝ) (ξ : ℤ → Step) => busemannScalingPath (dL (gammaOf W)) (X ξ) k) atTop
        wholeLineGlueZero (fun _ => W.lawZ)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) := by
  sorry

end BipolarUniversality
```

### `thm_1_6_sdp` - NEEDS APPROVAL

- Source: Thm 1.6, SDP
- Faithfulness note: As LDP; right half spectrally positive with index d_S/2 in (1,2), left half strictly stable with skewness `skS`.

File `Anchors/thm_1_6_sdp.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dL
public import BipolarUniversality.Frozen.Defs.dS
public import BipolarUniversality.Frozen.Defs.skL
public import BipolarUniversality.Frozen.Defs.skS
public import BipolarUniversality.Frozen.Defs.IsStrictStableLaw
public import BipolarUniversality.Frozen.Defs.IsNegStableSubordinatorLaw
public import BipolarUniversality.Frozen.Defs.IsSpectrallyPositiveStableLaw
public import BipolarUniversality.Frozen.Defs.busemannScalingPath
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureLawZ
public import Mathlib

/-!
# Theorem 1.6, SDP case: scaling limit of the Busemann function

`paper.txt:L406-424`, PDF p. 8 (Theorem 1.6, second bullet; proof `paper.txt:L516-523`, PDF p. 9).  As `k → ∞` the process `{k^{-2/d_S} 𝒳(⌊kt⌋)}_{t ∈ ℝ}` converges in law, in the local Skorokhod topology on `ℝ`, to a process `X : ℝ → ℝ` such that `X|[0,∞)` is a `d_S/2`-stable Lévy process with only upward jumps and `X(-·)|[0,∞)` is a `d_S/2`-stable Lévy process with skewness `-sk_S`, independent of `X|[0,∞)`; all stable processes are strictly stable.
Conventions fixed by this statement (see `review/approvals/M2-surface-A.md`): "the local Skorokhod topology on ℝ" is the
DLQG1 whole-line càdlàg space `WholeLineCadlag` with its local `J₁` metric; the limit process `X` is described by the laws
`μR` of `X|[0,∞)` and `μL` of the right-continuous reversal `s ↦ X((-s)-)` of `X|(-∞,0]` (DLQG1 `wholeLineGlueZero`), which
are independent (product measure); stable laws are specified by the characteristic exponent (`IsStrictStableLaw`), the
scales are existentially quantified (the paper does not name them), `k → ∞` runs over real `k`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory Filter DirectedDistances.Probability
open scoped Topology

/-- Theorem 1.6 (SDP). For every measurable version `X` of the Busemann function of Proposition 1.5 (SDP), the rescaled
Busemann function `{k^{-2/d_S} X(⌊k t⌋)}_{t ∈ ℝ}` converges in law, as `k → ∞`, to the process glued at `0` from two
independent halves: `X|[0,∞)` of law `μR` (a strictly `d_S/2`-stable Lévy process with only upward jumps) and the reversal
of `X|(-∞,0]` of law `μL` (a strictly `d_S/2`-stable Lévy process with skewness `-sk_S`), with `γ = gammaOf W`. -/
theorem thm_1_6_sdp (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ (cR cL : ℝ) (μR μL : ProbabilityMeasure CadlagLocalZero),
      IsSpectrallyPositiveStableLaw (dS (gammaOf W) / 2) cR μR ∧
      IsStrictStableLaw (dS (gammaOf W) / 2) cL (-skS (gammaOf W)) μL ∧
      TendstoInDistribution
        (fun (k : ℝ) (ξ : ℤ → Step) => busemannScalingPath (dS (gammaOf W)) (X ξ) k) atTop
        wholeLineGlueZero (fun _ => W.lawZ)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) := by
  sorry

end BipolarUniversality
```

### `thm_1_9_va` - NEEDS APPROVAL

- Source: Thm 1.9 (va), (1.14)-(1.17); AUTO-7 split
- Faithfulness note: `exists c > 0` with `o(k^{-d/2})` asymptotics; (1.17) constants substituted.

File `Anchors/thm_1_9_va.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaL
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaR
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dL
public import BipolarUniversality.Frozen.Defs.dS
public import Mathlib

/-!
# Theorem 1.9 (va): tail estimates for the LDP Busemann function

`paper.txt:L473-513`, PDF p. 9 (Theorem 1.9 (va), (1.14)-(1.17); AUTO-7).  Let XDP = LDP and let `𝒳` be the Busemann function of Proposition 1.5.  There is a constant `c_L > 0` such that as `k → ∞`: `P(𝒳(1) - 𝒳(0) < -k) = c_L k^{-d_L/2} + o(k^{-d_L/2})` (1.14), `P(𝒳(0) - 𝒳(-1) > k) = c_L^+ k^{-d_L/2} + o(k^{-d_L/2})` (1.15), `P(𝒳(0) - 𝒳(-1) < -k) = c_L^- k^{-d_L/2} + o(k^{-d_L/2})` (1.16), where `c_L^+ = c_L σ_L σ_R / (2 ν(1,-1))` and `c_L^- = -ρ c_L σ_L σ_R / ν(1,-1)` (1.17) (substituted below).
One anchor with a shared witness `c_L`; `d_L = dL (gammaOf W)`, `σ_L, σ_R, ρ` the frozen `sigmaL, sigmaR, rho`, `ν(1,-1) = nuMass east`; `k → ∞` over real `k`.
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory Filter Asymptotics
open scoped Topology

/-- Theorem 1.9 (va): for every measurable version `X` of the LDP Busemann function there is `c_L > 0` with (1.14)-(1.16),
the constants `c_L^±` of (1.17) being substituted. -/
theorem thm_1_9_va (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.ldp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ cL : ℝ, 0 < cL ∧
      ((fun k : ℝ => W.lawZ.real {ξ | ((X ξ 1 - X ξ 0 : ℤ) : ℝ) < -k} -
          cL * k ^ (-(dL (gammaOf W) / 2))) =o[atTop] fun k : ℝ => k ^ (-(dL (gammaOf W) / 2))) ∧
      ((fun k : ℝ => W.lawZ.real {ξ | k < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} -
          (cL * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal))) * k ^ (-(dL (gammaOf W) / 2))) =o[atTop]
        fun k : ℝ => k ^ (-(dL (gammaOf W) / 2))) ∧
      ((fun k : ℝ => W.lawZ.real {ξ | ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) < -k} -
          (cL * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal)) * k ^ (-(dL (gammaOf W) / 2))) =o[atTop]
        fun k : ℝ => k ^ (-(dL (gammaOf W) / 2))) := by
  sorry

end BipolarUniversality
```

### `thm_1_9_vb` - NEEDS APPROVAL

- Source: Thm 1.9 (vb), (1.18)-(1.21)
- Faithfulness note: As va for SDP.

File `Anchors/thm_1_9_vb.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaL
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaR
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dL
public import BipolarUniversality.Frozen.Defs.dS
public import Mathlib

/-!
# Theorem 1.9 (vb): tail estimates for the SDP Busemann function

`paper.txt:L473-513`, PDF p. 9 (Theorem 1.9 (vb), (1.18)-(1.21); AUTO-7).  Let XDP = SDP and let `𝒳` be the Busemann function of Proposition 1.5.  There is a constant `c_S > 0` such that as `k → ∞`: `P(𝒳(1) - 𝒳(0) > k) = c_S k^{-d_S/2} + o(k^{-d_S/2})` (1.18), `P(𝒳(0) - 𝒳(-1) > k) = c_S^+ k^{-d_S/2} + o(k^{-d_S/2})` (1.19), `P(𝒳(0) - 𝒳(-1) < -k) = c_S^- k^{-d_S/2} + o(k^{-d_S/2})` (1.20), where `c_S^+ = -ρ c_S σ_L σ_R / ν(1,-1)` and `c_S^- = c_S σ_L σ_R / (2 ν(1,-1))` (1.21) (substituted below).
The last sentence of the theorem (both expectations vanish) is the separate anchor `thm_1_9_vb_centered` (no shared witness).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory Filter Asymptotics
open scoped Topology

/-- Theorem 1.9 (vb): for every measurable version `X` of the SDP Busemann function there is `c_S > 0` with (1.18)-(1.20),
the constants `c_S^±` of (1.21) being substituted. -/
theorem thm_1_9_vb (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∃ cS : ℝ, 0 < cS ∧
      ((fun k : ℝ => W.lawZ.real {ξ | k < ((X ξ 1 - X ξ 0 : ℤ) : ℝ)} -
          cS * k ^ (-(dS (gammaOf W) / 2))) =o[atTop] fun k : ℝ => k ^ (-(dS (gammaOf W) / 2))) ∧
      ((fun k : ℝ => W.lawZ.real {ξ | k < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} -
          (cS * (-W.rho * W.sigmaL * W.sigmaR / (W.nuMass Step.east).toReal)) * k ^ (-(dS (gammaOf W) / 2))) =o[atTop]
        fun k : ℝ => k ^ (-(dS (gammaOf W) / 2))) ∧
      ((fun k : ℝ => W.lawZ.real {ξ | ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) < -k} -
          (cS * (W.sigmaL * W.sigmaR / (2 * (W.nuMass Step.east).toReal))) * k ^ (-(dS (gammaOf W) / 2))) =o[atTop]
        fun k : ℝ => k ^ (-(dS (gammaOf W) / 2))) := by
  sorry

end BipolarUniversality
```

### `thm_1_9_vb_centered` - NEEDS APPROVAL

- Source: Thm 1.9 (vb), centered-mean statement
- Faithfulness note: Two Integrable conjuncts plus two integrals equal to 0 (the Integrable conjuncts are an addition: without them the Bochner integral is junk-valued).

File `Anchors/thm_1_9_vb_centered.lean`:

```lean
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarBusemann.Frozen.Busemann.BusemannExistsAlong
public import BipolarBusemann.Frozen.Walk.Weights_nuMass
public import BipolarBusemann.Frozen.Diffusive.Weights_rho
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaL
public import BipolarBusemann.Frozen.Diffusive.Weights_sigmaR
public import BipolarUniversality.Frozen.Defs.gammaOf
public import BipolarUniversality.Frozen.Defs.dL
public import BipolarUniversality.Frozen.Defs.dS
public import Mathlib

/-!
# Theorem 1.9 (vb), last sentence: the SDP increments are centered

`paper.txt:L509-513`, PDF p. 9 ("Moreover, in this case `E[𝒳(0) - 𝒳(-1)] = E[𝒳(1) - 𝒳(0)] = 0`"; AUTO-7).  Integrability of both increments is part of the conclusion (a Bochner integral of a non-integrable function would be the junk value `0`).
-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann MeasureTheory Filter Asymptotics
open scoped Topology

/-- Theorem 1.9 (vb), last sentence: in the SDP case `X(0) - X(-1)` and `X(1) - X(0)` are integrable with expectation `0`. -/
theorem thm_1_9_vb_centered (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    Integrable (fun ξ => ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)) W.lawZ ∧
    Integrable (fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) W.lawZ ∧
    ∫ ξ, ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) ∂W.lawZ = 0 ∧
    ∫ ξ, ((X ξ 1 - X ξ 0 : ℤ) : ℝ) ∂W.lawZ = 0 := by
  sorry

end BipolarUniversality
```
