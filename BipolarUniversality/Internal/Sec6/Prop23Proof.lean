module

public import BipolarUniversality.Internal.Sec6.ZeroMeanInst
public import BipolarUniversality.Internal.Sec6.ZeroMeanMap

/-!
# Lemma 6.3 and Proposition 2.3 (proof)

Source: `paper.txt:L3622-L3672` (Lemma 6.3), `paper.txt:L1120-1129` (Proposition 2.3), PDF pp. 19, 57.

`zero_means`: Lemma 6.3 for measurable versions `X` (along `{x_k}`) and `Y` (along `{y_k}`) of the SDP Busemann
functions: the increments `𝒳(1) - 𝒳(0)`, `𝒴(1) - 𝒴(0)` are integrable with mean zero.  It combines the map
side (`ae_X_neg`, `ae_Y_neg`: the Busemann functions are negative infinitely often, from the cut vertices
of [BGW26a, Proposition 3.3]) with `zero_means_of_infinitely_neg` (strong law of large numbers and the
functional equation).

`prop_2_3_proof`: Proposition 2.3, with binders and conclusion identical to `BipolarUniversality.prop_2_3`
(`Frozen/Anchors/prop_2_3.lean`, which is not imported here); it is `prop_2_3_of_zero_means` with the four
extra hypotheses supplied by `zero_means`.
-/

@[expose] public section

namespace BipolarUniversality.Sec6

open BipolarBusemann MeasureTheory Filter Asymptotics
open scoped Topology

/-- **Lemma 6.3** (zero means) for the SDP Busemann functions. -/
theorem zero_means (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat)) :
    Integrable (fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) W.lawZ ∧
    ∫ ξ, ((X ξ 1 - X ξ 0 : ℤ) : ℝ) ∂W.lawZ = 0 ∧
    Integrable (fun ξ => ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ)) W.lawZ ∧
    ∫ ξ, ((Y ξ 1 - Y ξ 0 : ℤ) : ℝ) ∂W.lawZ = 0 :=
  zero_means_of_infinitely_neg hX hBX hY hBY (ae_X_neg W hBX) (ae_Y_neg W hBY)

/-- Proposition 2.3 (Laplace expansions for the SDP case). -/
theorem prop_2_3_proof (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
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
  obtain ⟨hXint, hXmean, hYint, hYmean⟩ := zero_means W X hX hBX Y hY hBY
  exact prop_2_3_of_zero_means W X hX hBX Y hY hBY hXint hXmean hYint hYmean

end BipolarUniversality.Sec6
