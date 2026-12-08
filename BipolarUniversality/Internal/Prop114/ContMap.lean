module

public import Mathlib
public import BipolarUniversality.Internal.Prop114.Drawup

/-!
# Continuity of the maximal drawup on `C(ℝ≥0, ℝ × ℝ)`

`Gfun f = DU (fun t => (f t).1)` is continuous for the compact-open topology (it is `2`-Lipschitz
for the sup norm on `[0,1]`).  This is the continuous mapping step of the proof of Proposition 1.14
(erratum E-2: the functional is the maximal drawup, with `inf` over `[0,t]`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open BipolarBusemann.Infrastructure.Brownian

namespace BipolarUniversality.Prop114

/-- The maximal drawup of the first coordinate of a planar continuous path. -/
def Gfun (f : C(ℝ≥0, ℝ × ℝ)) : ℝ := DU (fun t => (f t).1)

/-- Extension of a function on `[0,1]` to `ℝ≥0` by clamping. -/
def ext01 (g : C(Set.Icc (0 : ℝ≥0) 1, ℝ)) (t : ℝ≥0) : ℝ :=
  g (Set.projIcc (0 : ℝ≥0) 1 zero_le_one t)

theorem bnd_ext01 (g : C(Set.Icc (0 : ℝ≥0) 1, ℝ)) : Bnd (ext01 g) :=
  ⟨‖g‖, fun t _ => by
    have := g.norm_coe_le_norm (Set.projIcc (0 : ℝ≥0) 1 zero_le_one t)
    simpa [ext01] using this⟩

/-- The `2`-Lipschitz bound for the drawup of the extension. -/
theorem lipschitz_DU_ext01 : LipschitzWith 2 (fun g : C(Set.Icc (0 : ℝ≥0) 1, ℝ) => DU (ext01 g)) := by
  refine LipschitzWith.of_dist_le_mul fun g h => ?_
  rw [Real.dist_eq]
  have := abs_DU_sub_le (bnd_ext01 g) (bnd_ext01 h) (ε := dist g h) (fun t _ => by
    have := ContinuousMap.dist_apply_le_dist (f := g) (g := h)
      (Set.projIcc (0 : ℝ≥0) 1 zero_le_one t)
    rwa [Real.dist_eq] at this)
  simpa [mul_comm] using this

/-- Restriction of the first coordinate of a planar path to `[0,1]`. -/
def restr01 (f : C(ℝ≥0, ℝ × ℝ)) : C(Set.Icc (0 : ℝ≥0) 1, ℝ) :=
  (ContinuousMap.fst : C(ℝ × ℝ, ℝ)).comp (f.comp ⟨Subtype.val, continuous_subtype_val⟩)

theorem continuous_restr01 : Continuous restr01 := by
  have h1 := ContinuousMap.continuous_precomp (Z := ℝ × ℝ)
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ≥0) 1, ℝ≥0))
  have h2 := ContinuousMap.continuous_postcomp (X := Set.Icc (0 : ℝ≥0) 1)
    (ContinuousMap.fst : C(ℝ × ℝ, ℝ))
  exact h2.comp h1

theorem Gfun_eq (f : C(ℝ≥0, ℝ × ℝ)) : Gfun f = DU (ext01 (restr01 f)) := by
  unfold Gfun
  refine DU_congr fun t ht => ?_
  simp [ext01, restr01, Set.projIcc_of_mem _ (show t ∈ Set.Icc (0 : ℝ≥0) 1 from ⟨zero_le, ht⟩)]

theorem continuous_Gfun : Continuous Gfun := by
  have : Gfun = (fun g : C(Set.Icc (0 : ℝ≥0) 1, ℝ) => DU (ext01 g)) ∘ restr01 := by
    funext f; exact Gfun_eq f
  rw [this]
  exact lipschitz_DU_ext01.continuous.comp continuous_restr01

end BipolarUniversality.Prop114

end
