/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Geodesic.XDPKind
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # `charFunH`: the characteristic function `H` of the increment `𝒴(1) - 𝒴(0)`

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
