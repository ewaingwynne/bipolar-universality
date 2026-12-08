/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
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
