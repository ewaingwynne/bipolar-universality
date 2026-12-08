/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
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
