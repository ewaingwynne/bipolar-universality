/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Frozen.Defs.charFunH

/-! # `laplacePhi`: the Laplace transform `Φ(y) = H(iy)`

-/

@[expose] public section

namespace BipolarUniversality

open BipolarBusemann

/-- The Laplace transform `Φ(y) = H(i y)`, `y ≥ 0` (2.1), (2.5): `E[e^{y 𝒴(1)}]` in the LDP case,
`E[e^{-y 𝒴(1)}]` in the SDP case. -/
noncomputable def laplacePhi (W : Weights) (xdp : XDPKind) (Y : (ℤ → Step) → ℕ → ℤ) (y : ℝ) : ℂ :=
  charFunH W xdp Y (Complex.I * y)

end BipolarUniversality
