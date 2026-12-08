/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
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
