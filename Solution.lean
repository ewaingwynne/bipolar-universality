/-
Portions adapted from DLQG1, copyright (c) 2026 DirectedDistances contributors.
All rights reserved. Apache License 2.0. See ATTRIBUTION.md for files and changes.
Other definitions are from bipolar-busemann and bipolar-universality.
-/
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
public import BipolarUniversality.Frozen.Anchors.thm_1_6_ldp
public import BipolarUniversality.Frozen.Anchors.thm_1_6_sdp
import all DirectedDistances.Probability.SkorokhodJ1WholeLineLocal
import all DirectedDistances.Probability.WholeLineGlueLaw
import all DirectedDistances.Probability.SkorokhodJ1LocalLawCriterionFinal
public import BipolarUniversality.Frozen.Anchors.lemma_8_2
public import BipolarUniversality.Frozen.Anchors.prop_1_14
import BipolarUniversality.Internal.Prop114.Limit

/-!
# Proofs for the 26 selected declarations of arXiv:2612.18916v1

The first group applies the proved results for the seven weight families, the Busemann
function, its increment tails and the finite-map estimates. For Theorem 1.6 we identify
the explicit window metrics with the library metrics and apply the two path limits.
For Proposition 1.14 we use the original Wiener measure and prove its uniqueness from the
finite-dimensional distributions. Each section uses the same statements as the Challenge.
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

/-! ## Local Skorokhod topology and Theorem 1.6 -/

namespace BipolarUniversality.Palomar16

open BipolarBusemann MeasureTheory Filter TopologicalSpace
open scoped Topology

namespace PalomarJ1

/-- Increasing bijections of the closed time interval compare two windowed paths. -/
noncomputable def windowDistance (T : ℝ) (x y : Set.Icc (0 : ℝ) T → ℝ) : ℝ :=
  ⨅ φ : OrderIso (Set.Icc (0 : ℝ) T) (Set.Icc (0 : ℝ) T),
    max (⨆ t : Set.Icc (0 : ℝ) T, |(φ t : ℝ) - (t : ℝ)|)
        (⨆ t : Set.Icc (0 : ℝ) T, |x (φ t) - y t|)

/-- The half-line cutoff decreases linearly from one at n to zero at n + 1. -/
noncomputable def halfWindow (n : ℕ) (x : Set.Ici (0 : ℝ) → ℝ)
    (t : Set.Icc (0 : ℝ) ((n : ℝ) + 1)) : ℝ :=
  x ⟨t.1, t.2.1⟩ * max 0 (min 1 ((n : ℝ) + 1 - (t : ℝ)))

/-- Local J₁ distance on càdlàg paths on the positive half-line. -/
noncomputable def halfDistance (x y : Set.Ici (0 : ℝ) → ℝ) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
    min 1 (windowDistance ((n : ℝ) + 1) (halfWindow n x) (halfWindow n y))

/-- The centered window is parameterized from its left endpoint −(n + 1). -/
noncomputable def wholeWindow (n : ℕ) (x : ℝ → ℝ)
    (u : Set.Icc (0 : ℝ) (2 * ((n : ℝ) + 1))) : ℝ :=
  let t := (u : ℝ) - ((n : ℝ) + 1)
  max 0 (min 1 ((n : ℝ) + 1 - |t|)) * x t

/-- Local J₁ distance on càdlàg paths on the real line. -/
noncomputable def wholeDistance (x y : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
    min 1 (windowDistance (2 * ((n : ℝ) + 1)) (wholeWindow n x) (wholeWindow n y))

end PalomarJ1

/-! ## Path spaces with the local J₁ metric and its Borel sets -/

/-- The four properties required to construct the corresponding metric space. -/
def MetricLaws {A : Type} (d : A → A → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
  (∀ x y z, d x z ≤ d x y + d y z) ∧ (∀ {x y}, d x y = 0 → x = y)

/-- Real-valued càdlàg paths on the positive half-line including zero. -/
abbrev CadlagLocal := {x : Set.Ici (0 : ℝ) → ℝ // IsCadlag x}

/-- The explicit local distance on this space. -/
noncomputable def halfDist (x y : CadlagLocal) := PalomarJ1.halfDistance x.1 y.1

/-- The window formula gives an actual metric on these paths. -/
theorem halfMetricLaws : MetricLaws halfDist := by
  let m := DirectedDistances.Probability.j1LocalMetricSpace
  exact ⟨m.dist_self, m.dist_comm, m.dist_triangle, fun h => m.eq_of_dist_eq_zero h⟩

/-- The metric induced by the window formula on this path space. -/
@[instance_reducible] noncomputable def halfMetric : MetricSpace CadlagLocal where
  dist := halfDist
  dist_self := halfMetricLaws.1
  dist_comm := halfMetricLaws.2.1
  dist_triangle := halfMetricLaws.2.2.1
  eq_of_dist_eq_zero := fun h => halfMetricLaws.2.2.2 h

attribute [local instance high] halfMetric

/-- The local Skorokhod topology induced by this metric. -/
@[instance_reducible] noncomputable def halfTopology : TopologicalSpace CadlagLocal :=
  halfMetric.toUniformSpace.toTopologicalSpace

attribute [local instance high] halfTopology

/-- The σ-algebra generated by open sets in this local topology. -/
@[instance_reducible] noncomputable def halfBorel : MeasurableSpace CadlagLocal := borel CadlagLocal

attribute [local instance high] halfBorel

/-- The chosen measurable space is precisely the Borel space. -/
theorem halfBorelSpace : BorelSpace CadlagLocal := ⟨rfl⟩

attribute [local instance high] halfBorelSpace

/-- Real-valued càdlàg paths on the real line. -/
abbrev WholeLineCadlag := {x : ℝ → ℝ // IsCadlag x}

/-- The explicit local distance on this space. -/
noncomputable def wholeDist (x y : WholeLineCadlag) := PalomarJ1.wholeDistance x.1 y.1

/-- The window formula gives an actual metric on these paths. -/
theorem wholeMetricLaws : MetricLaws wholeDist := by
  let m := DirectedDistances.Probability.wholeLineLocalMetricSpace
  exact ⟨m.dist_self, m.dist_comm, m.dist_triangle, fun h => m.eq_of_dist_eq_zero h⟩

/-- The metric induced by the window formula on this path space. -/
@[instance_reducible] noncomputable def wholeMetric : MetricSpace WholeLineCadlag where
  dist := wholeDist
  dist_self := wholeMetricLaws.1
  dist_comm := wholeMetricLaws.2.1
  dist_triangle := wholeMetricLaws.2.2.1
  eq_of_dist_eq_zero := fun h => wholeMetricLaws.2.2.2 h

attribute [local instance high] wholeMetric

/-- The local Skorokhod topology induced by this metric. -/
@[instance_reducible] noncomputable def wholeTopology : TopologicalSpace WholeLineCadlag :=
  wholeMetric.toUniformSpace.toTopologicalSpace

attribute [local instance high] wholeTopology

/-- The σ-algebra generated by open sets in this local topology. -/
@[instance_reducible] noncomputable def wholeBorel : MeasurableSpace WholeLineCadlag := borel WholeLineCadlag

attribute [local instance high] wholeBorel

/-- The chosen measurable space is precisely the Borel space. -/
theorem wholeBorelSpace : BorelSpace WholeLineCadlag := ⟨rfl⟩

attribute [local instance high] wholeBorelSpace

/-- Half-line paths started at zero, with the induced measurable space. -/
abbrev CadlagLocalZero := {x : CadlagLocal // x.1 ⟨0, le_rfl⟩ = 0}

/-- Glue at zero using left limits on the negative side to obtain right continuity. -/
noncomputable def glue (p : CadlagLocalZero × CadlagLocalZero) (t : ℝ) : ℝ :=
  if ht : t ∈ Set.Ici (0 : ℝ) then p.1.1.1 ⟨t, ht⟩ else
    p.2.1.1.leftLim ⟨-t, neg_nonneg.mpr (le_of_lt (lt_of_not_ge (by simpa using ht)))⟩

/-- The glued path is càdlàg on all of ℝ. -/
theorem glueRegularity (p : CadlagLocalZero × CadlagLocalZero) : IsCadlag (glue p) :=
  DirectedDistances.Probability.wholeLineGlue_isCadlag p.1.1 p.2.1 p.1.2 p.2.2

/-- The gluing map used with a product measure in both conclusions. -/
noncomputable def wholeLineGlueZero (p : CadlagLocalZero × CadlagLocalZero) : WholeLineCadlag :=
  ⟨glue p, glueRegularity p⟩

/-- Floor interpolation is càdlàg for every positive time scaling. -/
theorem floorRegularity (X : ℤ → ℝ) (a b : ℝ) (hb : 0 < b) :
    IsCadlag (fun t : ℝ => a * X ⌊b * t⌋) :=
  DirectedDistances.Probability.floorStep_isCadlag X a b hb

/-! ## Scaling, independent increments and stable processes -/

/-- The parameter `γ` of (1.10) attached to a set of weights `W`: `γ = √((4/π) arccos(-ρ))`, where
`ρ = ρ(Ω)` is the correlation of (1.9) (the frozen `Weights.rho`). For `ρ ∈ (-1, 0)` this is the unique
`γ ∈ (0, √2)` with `ρ = -cos(γ² π / 4)`. -/
noncomputable def gammaOf (W : Weights) : ℝ := Real.sqrt (4 / Real.pi * Real.arccos (-W.rho))

/-- `d_L(γ) = 2 - γ² / 2` (1.13). -/
noncomputable def dL (γ : ℝ) : ℝ := 2 - γ ^ 2 / 2

/-- `d_S(γ) = 2 + γ² / 2` (1.13). -/
noncomputable def dS (γ : ℝ) : ℝ := 2 + γ ^ 2 / 2

/-- `ρ(γ) = -cos(γ² π / 4)`, the relation (1.10) between the correlation `ρ ∈ (-1, 0)` and the parameter
`γ ∈ (0, √2)`. -/
noncomputable def rhoOfGamma (γ : ℝ) : ℝ := -Real.cos (γ ^ 2 * Real.pi / 4)

/-- `sk_L(γ) = (1 + 2ρ) / (1 - 2ρ)` (1.13), with `ρ = rhoOfGamma γ` the correlation attached to `γ` by (1.10). -/
noncomputable def skL (γ : ℝ) : ℝ := (1 + 2 * rhoOfGamma γ) / (1 - 2 * rhoOfGamma γ)

/-- `sk_S(γ) = -(1 + 2ρ) / (1 - 2ρ)` (1.13), with `ρ = rhoOfGamma γ` the correlation attached to `γ` by (1.10). -/
noncomputable def skS (γ : ℝ) : ℝ := -((1 + 2 * rhoOfGamma γ) / (1 - 2 * rhoOfGamma γ))

/-- The characteristic exponent of a strictly `α`-stable Lévy process (`α ≠ 1`) with scale `c` and skewness `β`
(the parametrisation in which `β = (C⁺ - C⁻)/(C⁺ + C⁻)` for Lévy measure `α C^± |x|^{-α-1} dx`, i.e. the paper's
footnote 8): `Ψ(u) = c |u|^α (1 - i β tan(π α / 2) sign u)`, so that `E exp(i u Z_t) = exp(-t Ψ(u))`. -/
noncomputable def stableExponent (α c β : ℝ) (u : ℝ) : ℂ :=
  (c : ℂ) * ((|u| ^ α : ℝ) : ℂ) *
    (1 - Complex.I * (β : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ) *
      ((if 0 < u then (1 : ℝ) else if u < 0 then -1 else 0 : ℝ) : ℂ))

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

/-- `μ` is the law (on càdlàg paths started at `0`) of a strictly `α`-stable Lévy process, `0 < α < 2`, `α ≠ 1`, with
scale `c > 0` and skewness `β ∈ [-1, 1]`: the Lévy process with characteristic exponent `stableExponent α c β`. -/
def IsStrictStableLaw (α c β : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  0 < α ∧ α < 2 ∧ α ≠ 1 ∧ 0 < c ∧ -1 ≤ β ∧ β ≤ 1 ∧ LevyPartitionLaw (stableExponent α c β) μ

/-- `μ` is the law of the negative of a strictly `α`-stable subordinator with scale `c`: `α < 1` and `μ` is strictly
stable with skewness `-1`. -/
def IsNegStableSubordinatorLaw (α c : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  α < 1 ∧ IsStrictStableLaw α c (-1) μ

/-- `μ` is the law of a strictly `α`-stable Lévy process with scale `c` and only upward jumps: `1 < α` and `μ` is strictly
stable with skewness `1`. -/
def IsSpectrallyPositiveStableLaw (α c : ℝ) (μ : ProbabilityMeasure CadlagLocalZero) : Prop :=
  1 < α ∧ IsStrictStableLaw α c 1 μ

/-- The rescaled floor path `t ↦ k^{-2/d} 𝒳(⌊k t⌋)` of Theorem 1.6, for a Busemann function `X : ℤ → ℤ` (`X k = 𝒳(k)`),
a real scale `k` and an exponent `d`, as an element of the whole-line càdlàg space. For `k < 1` the value is the junk path
for `max k 1` (so that the path is càdlàg for every `k`); only `k → ∞` is ever used. -/
noncomputable def busemannScalingPath (d : ℝ) (X : ℤ → ℤ) (k : ℝ) : WholeLineCadlag :=
  ⟨fun t => (max k 1) ^ (-(2 / d)) * (X ⌊max k 1 * t⌋ : ℝ),
    floorRegularity (fun j => (X j : ℝ)) _ (max k 1) (by positivity)⟩

/-- The two-sided walk law is a probability measure. -/
theorem lawZ_prob (W : Weights) : IsProbabilityMeasure W.lawZ :=
  BipolarUniversality.instIsProbabilityMeasureLawZ W

attribute [local instance high] lawZ_prob

/-! ## Theorem 1.6 -/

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
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) :=
  BipolarUniversality.thm_1_6_ldp W X hX hB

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
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) :=
  BipolarUniversality.thm_1_6_sdp W X hX hB

end BipolarUniversality.Palomar16

/-! ## Diagonal weights, Lemma 8.2 and Proposition 1.14 -/

namespace BipolarUniversality

open BipolarBusemann MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open BipolarBusemann.Infrastructure.Brownian

namespace Palomar114

/-- The two-sided i.i.d. step law is a probability measure. -/
theorem lawZ_prob (D : DiagWeights) : IsProbabilityMeasure D.lawZ :=
  by exact BipolarUniversality.instIsProbabilityMeasureDiagLawZ D

attribute [local instance high] lawZ_prob

/-- Lemma 8.2. Both diameters are one plus the discrete maximum drawup at every time. -/
theorem lemma_8_2 (D : DiagWeights) :
    ∀ᵐ ξ ∂D.lawZ, ∀ n : ℕ,
      diamL (stage ξ 0 n) = (((1 + drawupMax ξ n).toNat : ℕ∞) : WithBot ℕ∞) ∧
      diamS (stage ξ 0 n) = ((1 + drawupMax ξ n).toNat : ℕ∞) :=
  by exact BipolarUniversality.lemma_8_2 D

/-- Proposition 1.14. The unique standard Brownian law gives the limit for both diameters. -/
theorem prop_1_14 :
    ∃ μ : ProbabilityMeasure ContPath,
      IsBrownianReal (fun (t : ℝ≥0) (ω : ContPath) => ω.1 t) (μ : Measure ContPath) ∧
      (∀ ν : Measure ContPath,
        IsBrownianReal (fun (t : ℝ≥0) (ω : ContPath) => ω.1 t) ν → ν = (μ : Measure ContPath)) ∧
      ∀ D : DiagWeights,
        TendstoInDistribution
            (fun (n : ℕ) (ξ : ℤ → Step) =>
              (((diamL (stage ξ 0 n)).unbotD 0 : ℕ∞).toNat : ℝ) / Real.sqrt n)
            atTop (fun f : ContPath => D.sigmaL * maxDrawup f) (fun _ => D.lawZ) (μ : Measure ContPath) ∧
          TendstoInDistribution
            (fun (n : ℕ) (ξ : ℤ → Step) => ((diamS (stage ξ 0 n)).toNat : ℝ) / Real.sqrt n)
            atTop (fun f : ContPath => D.sigmaL * maxDrawup f) (fun _ => D.lawZ) (μ : Measure ContPath) := by
  refine ⟨⟨wienerMeasure, inferInstance⟩, Prop114.isBrownianReal_coord, ?_,
    BipolarUniversality.prop_1_14⟩
  intro ν hν
  show ν = wienerMeasure
  -- The evaluation maps determine the pushforward to the full product.
  have projective (ρ : Measure ContPath)
      (hρ : IsBrownianReal (fun (t : ℝ≥0) (ω : ContPath) => ω.1 t) ρ) :
      IsProjectiveLimit (α := fun _ : ℝ≥0 => ℝ) (ρ.map Subtype.val)
        BrownianReal.projectiveFamily := by
    intro I
    have hr : Measurable (I.restrict : (ℝ≥0 → ℝ) → I → ℝ) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply i.1
    rw [Measure.map_map hr measurable_subtype_coe]
    exact (hρ.hasLaw I).map_eq
  have hm := (projective ν hν).unique (projective wienerMeasure Prop114.isBrownianReal_coord)
  -- A measurable set of continuous paths is a preimage under the inclusion.
  apply Measure.ext
  intro s hs
  obtain ⟨t, ht, rfl⟩ := hs
  rw [← Measure.map_apply measurable_subtype_coe ht, hm,
    Measure.map_apply measurable_subtype_coe ht]

end Palomar114
end BipolarUniversality
