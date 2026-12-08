module

public import Mathlib
public import BipolarBusemann.Frozen.Walk.Weights_lawZ
public import BipolarBusemann.Frozen.Walk.instMeasurableSpaceStep
public import BipolarBusemann.Frozen.Infinite.shiftSeq
public import BipolarBusemann.Frozen.Infinite.xk
public import BipolarBusemann.Frozen.Busemann.BusemannAlong
public import BipolarUniversality.Frozen.Defs.instIsProbabilityMeasureLawZ
public import BipolarUniversality.Frozen.Defs.busemannScalingPath
public import BipolarUniversality.Frozen.Anchors.prop_1_7_i
public import BipolarUniversality.Frozen.Anchors.prop_1_7_ii
public import BipolarUniversality.Infrastructure.StableFCLT.RealK

/-!
# Theorem 1.6: reduction of the Busemann function to a two-sided walk (packet P7)

For a measurable version `X` of a Busemann function, the increments
`ξ_k = X(k) - X(k-1)` are measurable, independent, identically distributed on `k ≥ 1` and on
`k ≤ 0` (sealed Proposition 1.7 (i), (ii)), and almost surely `X(j)` is the two-sided walk of `ξ`
because `X(0) = 0` (Busemann property).  `busemann_fclt_of_tails` feeds this into the whole-line
stable FCLT `wholeLine_fclt_stable_busemannScalingPath`, with the tail hypotheses stated in the
shape of Theorem 1.9.
-/

public section

namespace BipolarUniversality.Thm16

open BipolarBusemann MeasureTheory ProbabilityTheory Filter Asymptotics
open DirectedDistances.Probability
open scoped Topology

/-- The increment `ξ_k = X(k) - X(k-1)` as a real random variable. -/
noncomputable def incr (X : (ℤ → Step) → ℤ → ℤ) (k : ℤ) (ξ : ℤ → Step) : ℝ :=
  ((X ξ k - X ξ (k - 1) : ℤ) : ℝ)

theorem measurable_incr {X : (ℤ → Step) → ℤ → ℤ} (hX : Measurable X) (k : ℤ) :
    Measurable (incr X k) := by
  have h1 : ∀ j, Measurable fun ξ => X ξ j := fun j => (measurable_pi_iff.mp hX) j
  have : Measurable fun ξ => X ξ k - X ξ (k - 1) := (h1 k).sub (h1 (k - 1))
  exact (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp this

theorem incr_one (X : (ℤ → Step) → ℤ → ℤ) :
    incr X 1 = fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ) := by
  funext ξ; simp [incr]

theorem incr_zero (X : (ℤ → Step) → ℤ → ℤ) :
    incr X 0 = fun ξ => ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) := by
  funext ξ; simp [incr]

/-- Almost surely `X(0) = 0`, and `X` is the two-sided walk of its increments. -/
theorem ae_twoSidedWalk_incr (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1)) :
    ∀ᵐ ξ ∂W.lawZ, ∀ j : ℤ,
      ((X ξ j : ℤ) : ℝ) = twoSidedWalk (fun k ξ' => incr X k ξ') j ξ := by
  filter_upwards [hB] with ξ hξ j
  obtain ⟨u, _, h0, _⟩ := hξ
  have h0' : X ξ 0 = 0 := h0
  have := StableFCLT.twoSidedWalk_telescope (fun k ξ' => ((X ξ' k : ℤ) : ℝ)) ξ (by simp [h0']) j
  rw [← this]
  congr 1
  funext k ξ'
  simp [incr]

/-- The whole-line stable FCLT for a Busemann function, with the four increment tails and the two
mean conditions as hypotheses (stated as in Theorem 1.9). -/
theorem busemann_fclt_of_tails (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ)
    (hX : Measurable X)
    (hB : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    {α CRp CRm CLp CLm : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (hRup : (fun x : ℝ => W.lawZ.real {ξ | x < ((X ξ 1 - X ξ 0 : ℤ) : ℝ)} - CRp * x ^ (-α))
      =o[atTop] fun x : ℝ => x ^ (-α))
    (hRlow : (fun x : ℝ => W.lawZ.real {ξ | ((X ξ 1 - X ξ 0 : ℤ) : ℝ) < -x} - CRm * x ^ (-α))
      =o[atTop] fun x : ℝ => x ^ (-α))
    (hLup : (fun x : ℝ => W.lawZ.real {ξ | x < ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)} - CLp * x ^ (-α))
      =o[atTop] fun x : ℝ => x ^ (-α))
    (hLlow : (fun x : ℝ => W.lawZ.real {ξ | ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) < -x} - CLm * x ^ (-α))
      =o[atTop] fun x : ℝ => x ^ (-α))
    (hmeanR : 1 < α → Integrable (fun ξ => ((X ξ 1 - X ξ 0 : ℤ) : ℝ)) W.lawZ ∧
      ∫ ξ, ((X ξ 1 - X ξ 0 : ℤ) : ℝ) ∂W.lawZ = 0)
    (hmeanL : 1 < α → Integrable (fun ξ => ((X ξ 0 - X ξ (-1) : ℤ) : ℝ)) W.lawZ ∧
      ∫ ξ, ((X ξ 0 - X ξ (-1) : ℤ) : ℝ) ∂W.lawZ = 0) :
    ∃ μR μL : ProbabilityMeasure CadlagLocalZero,
      LevyPartitionLaw (StableFCLT.levyExponent α CRp CRm) μR ∧
      LevyPartitionLaw (StableFCLT.levyExponent α CLm CLp) μL ∧
      TendstoInDistribution
        (fun (K : ℝ) (ξ : ℤ → Step) => busemannScalingPath (2 * α) (X ξ) K) atTop
        wholeLineGlueZero (fun _ => W.lawZ)
        ((μR : Measure CadlagLocalZero).prod (μL : Measure CadlagLocalZero)) := by
  have hind : iIndepFun (fun k => incr X k) W.lawZ := by
    have h := prop_1_7_i W xdp X hX hB
    exact h.comp (fun _ (z : ℤ) => (z : ℝ)) (fun _ => measurable_of_countable _)
  obtain ⟨hiR, hiL⟩ := prop_1_7_ii W xdp X hX hB
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  have hidR : ∀ k : ℤ, 1 ≤ k → IdentDistrib (incr X k) (incr X 1) W.lawZ W.lawZ :=
    fun k hk => (hiR k hk).comp hcast
  have hidL : ∀ k : ℤ, k ≤ 0 → IdentDistrib (incr X k) (incr X 0) W.lawZ W.lawZ :=
    fun k hk => by
      rw [incr_zero]
      exact (hiL k hk).comp hcast
  have e1 := incr_one X
  have e0 := incr_zero X
  refine StableFCLT.wholeLine_fclt_stable_busemannScalingPath W.lawZ (fun k => incr X k) X
    (ae_twoSidedWalk_incr W xdp X hB) (measurable_incr hX) hind hidR hidL hα0 hα2 hα1
    ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [e1] using hRup
  · simpa only [e1, lt_neg] using hRlow
  · simpa only [e0] using hLup
  · simpa only [e0, lt_neg] using hLlow
  · simpa only [e1] using hmeanR
  · simpa only [e0] using hmeanL

end BipolarUniversality.Thm16
