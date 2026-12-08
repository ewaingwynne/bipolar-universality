module

public import Mathlib
public import BipolarUniversality.Internal.Prop114.Donsker
public import BipolarUniversality.Internal.Prop114.ContMap
public import BipolarUniversality.Internal.Prop114.DiscDU

/-!
# Comparison of the discrete drawup with the drawup of the polygonal path

For `n ≥ 1`, `D_n / √n` is the maximal drawup of the step path, hence within `2 ε` of the maximal
drawup of the polygonal path whenever the two paths are uniformly `ε`-close on `[0,1]`; the paths are
close in probability (Donsker's polygonal-versus-step lemma), so the difference tends to `0` in measure.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter
open BipolarBusemann BipolarBusemann.Infrastructure.Brownian
open BipolarBusemann.Infrastructure.Walk.Donsker

namespace BipolarUniversality.Prop114

variable (D : DiagWeights)

/-- `D_n / √n`. -/
def Vn (n : ℕ) (ξ : ℤ → Step) : ℝ := ((drawupMax ξ n : ℤ) : ℝ) / √(n : ℝ)

/-- The maximal drawup of the polygonal path. -/
def Un (n : ℕ) (ξ : ℤ → Step) : ℝ := Gfun (polyWalk incX zeroY n ξ)

theorem measurable_Vn (n : ℕ) : Measurable (Vn n) :=
  ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_drawupMax n)).div_const _

theorem Un_eq (n : ℕ) (ξ : ℤ → Step) :
    Un n ξ = DU (fun t : ℝ≥0 => polyFun (fun i => incX i ξ) n (t : ℝ)) := rfl

theorem bnd_poly (n : ℕ) (ξ : ℤ → Step) :
    Bnd (fun t : ℝ≥0 => polyFun (fun i => incX i ξ) n (t : ℝ)) := by
  have hc : Continuous (fun t : ℝ≥0 => polyFun (fun i => incX i ξ) n (t : ℝ)) :=
    (continuous_polyFun _ n).comp NNReal.continuous_coe
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨M, fun t ht => by simpa using hM t ⟨zero_le, ht⟩⟩

theorem Vn_eq_DU (n : ℕ) (hn : 0 < n) (ξ : ℤ → Step) :
    Vn n ξ = DU (fun t : ℝ≥0 => walkPath incX n ξ (t : ℝ)) := by
  set S : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, incX i ξ with hS
  have hSz : ∀ k, S k = (((Zwalk ξ (k : ℤ)).1 : ℤ) : ℝ) := fun k =>
    (Zwalk_fst_eq_sum ξ k).symm
  have hc : (0 : ℝ) ≤ (√(n : ℝ))⁻¹ := by positivity
  have h := DU_step S hc hn (Dn := ((drawupMax ξ n : ℤ) : ℝ))
    (fun j k hjk hkn => by
      rw [hSz, hSz, ← Int.cast_sub]
      exact_mod_cast drawupMax_ge ξ n hjk hkn)
    (by
      obtain ⟨j, k, hjk, hkn, he⟩ := drawupMax_attained ξ n
      refine ⟨j, k, hjk, hkn, ?_⟩
      rw [hSz, hSz, ← Int.cast_sub, he])
  have e : (fun t : ℝ≥0 => walkPath incX n ξ (t : ℝ)) = stepFun S (√(n : ℝ))⁻¹ n := rfl
  rw [e, h, Vn, div_eq_mul_inv, mul_comm]

theorem abs_Vn_sub_Un_le (n : ℕ) (hn : 0 < n) (ξ : ℤ → Step) {ε : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (polyFun (fun i => incX i ξ) n t, polyFun (fun i => zeroY i ξ) n t)
        (walkPath incX n ξ t, walkPath zeroY n ξ t) < ε) :
    |Vn n ξ - Un n ξ| ≤ 2 * ε := by
  set S : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, incX i ξ with hS
  have hc : (0 : ℝ) ≤ (√(n : ℝ))⁻¹ := by positivity
  have hb : Bnd (fun t : ℝ≥0 => walkPath incX n ξ (t : ℝ)) :=
    bnd_stepFun S hc n
  rw [Vn_eq_DU n hn ξ, Un_eq, abs_sub_comm]
  refine abs_DU_sub_le (bnd_poly n ξ) hb (fun t ht => ?_)
  have := h (t : ℝ) ⟨NNReal.coe_nonneg t, by exact_mod_cast ht⟩
  rw [Prod.dist_eq, Real.dist_eq] at this
  exact ((le_max_left _ _).trans_lt this).le |> fun h => by simpa using h

theorem tendstoInMeasure_Vn_sub_Un :
    TendstoInMeasure D.lawZ (fun n => Vn n - Un n) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hlim := tendsto_measure_poly_sub_walk (P := D.lawZ) (X := incX) (Y := zeroY)
    (identDistrib_incX D) (memLp_incX0 D) (memLp_const (0 : ℝ) : MemLp (fun _ : ℤ → Step => (0 : ℝ)) 2 D.lawZ)
    (T := 1) zero_le_one (ε := ε / 3) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine measure_mono fun ξ hξ => ?_
  simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero] at hξ ⊢
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have := abs_Vn_sub_Un_le n hn ξ (ε := ε / 3) (fun t ht => hcon t ht)
  rw [Real.norm_eq_abs] at hξ
  linarith

end BipolarUniversality.Prop114

end
