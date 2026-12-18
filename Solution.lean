module

public import BipolarUniversality.Frozen.Anchors.example_triangulation
public import BipolarUniversality.Frozen.Anchors.example_kangulation
public import BipolarUniversality.Frozen.Anchors.example_baxter
public import BipolarUniversality.Frozen.Anchors.example_schnyder
public import BipolarUniversality.Frozen.Anchors.example_poset_edges
public import BipolarUniversality.Frozen.Anchors.example_poset_vertices
public import BipolarUniversality.Frozen.Anchors.example_strong_baxter
public import BipolarUniversality.Frozen.Anchors.prop_1_5
public import BipolarUniversality.Frozen.Anchors.thm_1_9_va
public import BipolarUniversality.Frozen.Anchors.thm_1_9_vb
public import BipolarUniversality.Frozen.Anchors.thm_1_9_vb_centered
public import BipolarUniversality.Frozen.Anchors.def_1_10_wellDefined
public import BipolarUniversality.Frozen.Anchors.def_1_10_prob
public import BipolarUniversality.Frozen.Anchors.cor_1_11
public import BipolarUniversality.Frozen.Anchors.cor_1_12
public import BipolarUniversality.Frozen.Anchors.cor_1_13

/-!
# Proofs of the selected results

Each theorem applies its proved counterpart from the original library.
The proof modules have no import of the Challenge.
-/

@[expose] public section
namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology
open DirectedDistances.PlanarMap (DirectedMapWithMissing MapVertex dartTailVertex dartHeadVertex)

namespace Palomar


/-- Section 1.4. Uniform triangulations witness that the weight conditions can be met. -/
theorem example_triangulation :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b = if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 1 else 0) ∧
      W.nuMass Step.east = 1 / 3 ∧ W.nuMass (Step.face 1 0) = 1 / 3 ∧ W.nuMass (Step.face 0 1) = 1 / 3 ∧
      (∀ x y : ℕ, (x, y) ≠ (1, 0) → (x, y) ≠ (0, 1) → W.nuMass (Step.face x y) = 0) ∧
      W.rho = -1 / 2 ∧ gammaOf W = Real.sqrt (4 / 3) :=
  by exact BipolarUniversality.example_triangulation

/-- Section 1.4. Weights and parameters for bipolar-oriented k-angulations, k at least three. -/
theorem example_kangulation (k : ℕ) (hk : 3 ≤ k) :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b =
        if (a : ℕ) + (b : ℕ) = k then 2 / (((k - 1 : ℕ) : ℝ≥0) * ((k - 2 : ℕ) : ℝ≥0)) else 0) ∧
      W.nuMass Step.east = ((k - 2 : ℕ) : ℝ≥0∞) / (k : ℝ≥0∞) ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) =
        if x + y = k - 2 then 2 / ((k : ℝ≥0∞) * ((k - 1 : ℕ) : ℝ≥0∞)) else 0) ∧
      W.rho = -1 / 2 ∧ gammaOf W = Real.sqrt (4 / 3) :=
  by exact BipolarUniversality.example_kangulation k hk

/-- Section 1.4. The uniform bipolar map weights associated with Baxter permutations. -/
theorem example_baxter :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b = (1 / 2 : ℝ≥0) ^ ((a : ℕ) + (b : ℕ))) ∧
      W.nuMass Step.east = 1 / 2 ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) = (1 / 2 : ℝ≥0∞) ^ (x + y + 3)) ∧
      W.rho = -1 / 2 ∧ gammaOf W = Real.sqrt (4 / 3) :=
  by exact BipolarUniversality.example_baxter

/-- Section 1.4. The weights associated with Schnyder-wood decorated maps. -/
theorem example_schnyder :
    ∃ W : Weights,
      (∀ a b : ℕ+, W.ω a b = if b = 2 then (1 / 2 : ℝ≥0) ^ (a : ℕ) else 0) ∧
      W.nuMass Step.east = 1 / 2 ∧
      (∀ x y : ℕ, W.nuMass (Step.face x y) = if x = 1 then (1 / 2 : ℝ≥0∞) ^ (y + 2) else 0) ∧
      W.rho = -(1 / Real.sqrt 2) ∧ gammaOf W = 1 :=
  by exact BipolarUniversality.example_schnyder

/-- Section 1.4. Plane bipolar poset weights for enumeration by edges, including uniqueness of the parameter. -/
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
        gammaOf W = Real.sqrt (4 / Real.pi * Real.arccos ((2 - q) / 2)) :=
  by exact BipolarUniversality.example_poset_edges

/-- Section 1.4. Plane bipolar poset weights for enumeration by vertices. -/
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
      W.rho = -Real.cos (Real.pi / 5) ∧ gammaOf W = 2 / Real.sqrt 5 :=
  by exact BipolarUniversality.example_poset_vertices

/-- Section 1.4. Strong Baxter weights, including uniqueness of the parameter. -/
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
        gammaOf W = Real.sqrt (4 / Real.pi * Real.arccos ((1 - q) / 2)) :=
  by exact BipolarUniversality.example_strong_baxter

/-- Proposition 1.5. Almost sure existence and a measurable Busemann version for either distance, from the companion theorem. -/
theorem prop_1_5 (W : Weights) (xdp : XDPKind) :
    (∀ᵐ ξ ∂W.lawZ, BusemannExistsAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0))) ∧
    ∃ X : (ℤ → Step) → ℤ → ℤ, Measurable X ∧
      ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0) (xk (shiftSeq ξ 0)) (fun k => X ξ k.1) :=
  by exact BipolarUniversality.prop_1_5 W xdp

/-- Theorem 1.9 (va). Three longest-path increment tails share one positive scale, with the ratios in (1.17). -/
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
        fun k : ℝ => k ^ (-(dL (gammaOf W) / 2))) :=
  by exact BipolarUniversality.thm_1_9_va W X hX hB

/-- Theorem 1.9 (vb). Three shortest-path increment tails share one positive scale, with the ratios in (1.21). -/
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
        fun k : ℝ => k ^ (-(dS (gammaOf W) / 2))) :=
  by exact BipolarUniversality.thm_1_9_vb W X hX hB

/-- Theorem 1.9 (vb). Both shortest-path increments are integrable and centered. -/
theorem thm_1_9_vb_centered (W : Weights) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong XDPKind.sdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    Integrable (fun ξ => ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)) W.lawZ ∧
    Integrable (fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) W.lawZ ∧
    ∫ ξ, ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) ∂W.lawZ = 0 ∧
    ∫ ξ, ((X ξ 1 - X ξ 0 : ℤ) : ℝ) ∂W.lawZ = 0 :=
  by exact BipolarUniversality.thm_1_9_vb_centered W X hX hB

/-- Definition 1.10. The tilted law has a positive finite normalizing constant for each positive right length. -/
theorem def_1_10_wellDefined (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    0 < leftTiltedTotal W r ∧ leftTiltedTotal W r < ⊤ :=
  by exact BipolarUniversality.def_1_10_wellDefined W r hr

/-- Definition 1.10. The normalized left-tilted law is a probability measure. -/
theorem def_1_10_prob (W : Weights) (r : ℕ) (hr : 1 ≤ r) :
    IsProbabilityMeasure (leftTiltedLaw W r) :=
  by exact BipolarUniversality.def_1_10_prob W r hr

/-- Corollary 1.11. Joint high-probability distance bounds in a left-tilted map of right length r. -/
theorem cor_1_11 (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ r : ℕ, 1 ≤ r →
      1 - δ ≤ (leftTiltedLaw W r).real {m : MRight r |
        (∃ h : ℕ, geodLen? XDPKind.ldp m.2.2 = some h ∧
          C⁻¹ * (r : ℝ) ^ (2 / dL (gammaOf W)) ≤ h ∧ (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dL (gammaOf W))) ∧
        (∃ h : ℕ, geodLen? XDPKind.sdp m.2.2 = some h ∧
          (h : ℝ) ≤ C * (r : ℝ) ^ (2 / dS (gammaOf W))) ∧
        (∀ M : Rep m.1 m.2.1 r, Quotient.mk (isoSetoid m.1 m.2.1 r) M = m.2.2 →
          ∃ s y : MapVertex M.1, IsSourceV M.1 s ∧ IsRightBdyVtx M.1 y ∧
            (((⌈C⁻¹ * (r : ℝ) ^ (2 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
              XDPKind.sdp.dist s y)} :=
  by exact BipolarUniversality.cor_1_11 W δ hδ hδ1

/-- Corollary 1.12. Two-sided high-probability bounds for the longest-path diameter of an n-step cell. -/
theorem cor_1_12 (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n →
      1 - δ ≤ W.lawZ.real {ξ : ℤ → Step |
        (∃ x y : StageVtx (stage ξ 0 n),
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dL (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.ldp.dist x y) ∧
        (∀ x y : StageVtx (stage ξ 0 n),
          XDPKind.ldp.dist x y ≤
            (((⌊C * (n : ℝ) ^ (1 / dL (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞))} :=
  by exact BipolarUniversality.cor_1_12 W δ hδ hδ1

/-- Corollary 1.13. Joint shortest-path crossing estimates and a lower bound along the lower-right boundary. -/
theorem cor_1_13 (W : Weights) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n →
      1 - δ ≤ W.lawZ.real {ξ : ℤ → Step |
        (∀ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 →
          HasOutEdge (stage ξ 0 n) x.1 →
          ∃ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 ∧
            XDPKind.sdp.dist x y ≤
              (((⌊C * (n : ℝ) ^ (1 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)) ∧
        (∀ y : StageVtx (stage ξ 0 n), IsUpperBdyVtx (stage ξ 0 n) y.1 →
          HasInEdge (stage ξ 0 n) y.1 →
          ∃ x : StageVtx (stage ξ 0 n), IsLowerBdyVtx (stage ξ 0 n) x.1 ∧
            XDPKind.sdp.dist x y ≤
              (((⌊C * (n : ℝ) ^ (1 / dS (gammaOf W))⌋₊ : ℕ) : ℕ∞) : WithBot ℕ∞)) ∧
        (∃ x y : StageVtx (stage ξ 0 n), x.1 = ((stage ξ 0 n).edge 0).tail ∧
          IsLRHeadVtx (stage ξ 0 n) y.1 ∧
          (((⌈C⁻¹ * (n : ℝ) ^ (1 / dS (gammaOf W))⌉₊ : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
            XDPKind.sdp.dist x y)} :=
  by exact BipolarUniversality.cor_1_13 W δ hδ hδ1

end Palomar
end BipolarUniversality
