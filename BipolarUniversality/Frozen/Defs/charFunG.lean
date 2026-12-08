/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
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
