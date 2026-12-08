/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.Prop46Dec
import BipolarBusemann.Frozen.Anchors.thm_1_7_i
import BipolarBusemann.Frozen.Anchors.prop_1_8_v
import BipolarBusemann.Internal.Section4.Prop18YMain
import BipolarBusemann.Internal.Section4.Thm16Main

/-!
# Independence of the post-`τ` Busemann data (packets P5/P9, part 3)

`lawN_ind`: under the one-sided walk law `W.lawN`, with `X'` the Busemann function `busLim X ζ`, `Y'` the
function `busLimY X ζ`, the three variables
`X'(j+1)` (`= X'(j+1) - X'(0)`), the window `(X'(j+1+s) - X'(j+1))_{s ≤ ℓ}` and `Y'(1)` are mutually
independent.  Proof: transfer to `W.lawZ` and use independent increments of `X'` (`thm_1_7_i`) on the
disjoint index sets `{1..j+1}`, `{j+2..j+1+ℓ}`, and `Y' ⊥ X'|ℕ` (`prop_1_8_v`).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver
  BipolarBusemann.Infrastructure.Walk MeasureTheory ProbabilityTheory

theorem busLim_zero (X : XDPKind) (ζ : ℕ → Step) : busLim X ζ 0 = 0 := by
  unfold busLim; exact busAlong_self _ _ _ _

theorem sum_Icc_telescope (f : ℤ → ℤ) (a : ℤ) (m : ℕ) :
    ∑ i ∈ Finset.Icc (a + 1) (a + m), (f i - f (i - 1)) = f (a + m) - f a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : Finset.Icc (a + 1) (a + ((m + 1 : ℕ) : ℤ)) = insert (a + ((m + 1 : ℕ) : ℤ)) (Finset.Icc (a + 1) (a + m)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [this, Finset.sum_insert (by simp), ih]
    have : a + ((m + 1 : ℕ) : ℤ) - 1 = a + m := by push_cast; ring
    rw [this]; ring


theorem measurable_dlt_window (X : XDPKind) (j ℓ : ℕ) :
    Measurable (fun ζ : ℕ → Step => fun s : Fin (ℓ + 1) => dlt X ζ j s) :=
  measurable_pi_iff.2 fun _ => ((measurable_busLim X _).sub (measurable_busLim X _))

theorem lawN_ind (W : Weights) (X : XDPKind) (j ℓ : ℕ) (T : Set (Fin (ℓ + 1) → ℤ)) (S1 S3 : Set ℤ) :
    W.lawN ({ζ | (fun s : Fin (ℓ + 1) => dlt X ζ j s) ∈ T} ∩
        {ζ | busLim X ζ ((j + 1 : ℕ) : ℤ) ∈ S1} ∩ {ζ | busLimY X ζ 1 ∈ S3}) =
      W.lawN {ζ | (fun s : Fin (ℓ + 1) => dlt X ζ j s) ∈ T} *
        W.lawN {ζ | busLim X ζ ((j + 1 : ℕ) : ℤ) ∈ S1} * W.lawN {ζ | busLimY X ζ 1 ∈ S3} := by
  have hs0 : Measurable (fun ξ : ℤ → Step => shiftSeq ξ 0) := measurable_shiftSeq 0
  have hT : MeasurableSet {ζ : ℕ → Step | (fun s : Fin (ℓ + 1) => dlt X ζ j s) ∈ T} :=
    measurable_dlt_window X j ℓ (MeasurableSet.of_discrete (s := T))
  have h1 : MeasurableSet {ζ : ℕ → Step | busLim X ζ ((j + 1 : ℕ) : ℤ) ∈ S1} :=
    measurable_busLim X _ (MeasurableSet.of_discrete (s := S1))
  have h3 : MeasurableSet {ζ : ℕ → Step | busLimY X ζ 1 ∈ S3} :=
    measurable_busLimY X 1 (MeasurableSet.of_discrete (s := S3))
  have hlaw : ∀ {R : Set (ℕ → Step)}, MeasurableSet R →
      W.lawN R = W.lawZ ((fun ξ : ℤ → Step => shiftSeq ξ 0) ⁻¹' R) := fun {R} hR => by
    rw [← Measure.map_apply hs0 hR, map_shiftSeq_zero]
  rw [hlaw ((hT.inter h1).inter h3), hlaw hT, hlaw h1, hlaw h3]
  -- canonical versions
  set X₀ : (ℤ → Step) → ℤ → ℤ := fun ξ k => busLim X (shiftSeq ξ 0) k with hX₀
  set Y₀ : (ℤ → Step) → ℕ → ℤ := fun ξ k => busLimY X (shiftSeq ξ 0) k with hY₀
  have hX₀m : Measurable X₀ := measurable_busLim_shift X 0
  have hY₀m : Measurable Y₀ := measurable_busLimY_shift X 0
  have hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong X Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X₀ ξ k.1) :=
    (ae_thm16 W X).mono fun ξ h => h.2
  have hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong X (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y₀ ξ k.1.toNat) :=
    (ae_prop18_y W X).mono fun ξ h => h.2
  have hind : iIndepFun (fun (k : ℤ) (ξ : ℤ → Step) => X₀ ξ k - X₀ ξ (k - 1)) W.lawZ :=
    BipolarBusemann.thm_1_7_i W X X₀ hX₀m hBX
  have hYX := BipolarBusemann.prop_1_8_v W X X₀ hX₀m hBX Y₀ hY₀m hBY
  have hmX : ∀ k : ℤ, Measurable fun ξ => X₀ ξ k := fun k => (measurable_pi_apply k).comp hX₀m
  set S₁ : Finset ℤ := Finset.Icc 1 ((j : ℤ) + 1) with hS₁
  set S₂ : Finset ℤ := Finset.Icc ((j : ℤ) + 2) ((j : ℤ) + 1 + ℓ) with hS₂
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [hS₁, hS₂, Finset.mem_Icc] at hx hx'; omega
  have hI := hind.indepFun_finset S₁ S₂ hdisj
    (fun k => (hmX k).sub (hmX (k - 1)))
  set φ₁ : (S₁ → ℤ) → ℤ := fun x => ∑ i, x i with hφ₁
  set φ₂ : (S₂ → ℤ) → (Fin (ℓ + 1) → ℤ) := fun x s => ∑ i : S₂, if (i : ℤ) ≤ (j : ℤ) + 1 + (s : ℕ) then x i else 0
    with hφ₂
  have hI' := hI.comp (Measurable.of_discrete (f := φ₁)) (Measurable.of_discrete (f := φ₂))
  have e1 : ∀ ξ : ℤ → Step, busLim X (shiftSeq ξ 0) ((j + 1 : ℕ) : ℤ) =
      φ₁ (fun i : S₁ => X₀ ξ i - X₀ ξ (i - 1)) := by
    intro ξ
    have h := sum_Icc_telescope (fun k => X₀ ξ k) 0 (j + 1)
    simp only [zero_add] at h
    have h0 : X₀ ξ 0 = 0 := busLim_zero X _
    simp only [hφ₁]
    rw [Finset.sum_coe_sort S₁ (fun i => X₀ ξ i - X₀ ξ (i - 1))]
    simp only [hS₁]
    rw [show Finset.Icc (1 : ℤ) ((j : ℤ) + 1) = Finset.Icc 1 ((j + 1 : ℕ) : ℤ) by push_cast; rfl, h, h0]
    simp [hX₀]
  have e2 : ∀ ξ : ℤ → Step, (fun s : Fin (ℓ + 1) => dlt X (shiftSeq ξ 0) j s) =
      φ₂ (fun i : S₂ => X₀ ξ i - X₀ ξ (i - 1)) := by
    intro ξ
    funext s
    have h := sum_Icc_telescope (fun k => X₀ ξ k) ((j : ℤ) + 1) (s : ℕ)
    simp only [hφ₂]
    rw [Finset.sum_coe_sort S₂ (fun i => if i ≤ (j : ℤ) + 1 + ((s : ℕ) : ℤ) then X₀ ξ i - X₀ ξ (i - 1) else 0),
      ← Finset.sum_filter]
    have hf : S₂.filter (fun i => i ≤ (j : ℤ) + 1 + ((s : ℕ) : ℤ)) =
        Finset.Icc ((j : ℤ) + 1 + 1) ((j : ℤ) + 1 + ((s : ℕ) : ℤ)) := by
      ext x; simp only [hS₂, Finset.mem_filter, Finset.mem_Icc]
      have := s.2
      omega
    rw [hf, h]
    simp [dlt, hX₀]
  have hG : IndepFun (fun ξ : ℤ → Step => busLim X (shiftSeq ξ 0) ((j + 1 : ℕ) : ℤ))
      (fun ξ : ℤ → Step => fun s : Fin (ℓ + 1) => dlt X (shiftSeq ξ 0) j s) W.lawZ := by
    have := hI'
    simp only [Function.comp_def] at this
    convert this using 1
    · funext ξ; exact e1 ξ
    · funext ξ; exact e2 ξ
  set F₁ : (ℤ → Step) → ℤ := fun ξ => busLim X (shiftSeq ξ 0) ((j + 1 : ℕ) : ℤ) with hF₁
  set F₂ : (ℤ → Step) → (Fin (ℓ + 1) → ℤ) := fun ξ s => dlt X (shiftSeq ξ 0) j s with hF₂
  set F₃ : (ℤ → Step) → ℤ := fun ξ => busLimY X (shiftSeq ξ 0) 1 with hF₃
  have hψ : Measurable (fun v : ℕ → ℤ => (v (j + 1), fun s : Fin (ℓ + 1) => v (j + 1 + (s : ℕ)) - v (j + 1))) :=
    (measurable_pi_apply _).prodMk (measurable_pi_iff.2 fun s =>
      (measurable_pi_apply _).sub (measurable_pi_apply _))
  have hIY : IndepFun F₃ (fun ξ => (F₁ ξ, F₂ ξ)) W.lawZ := by
    have := hYX.comp (measurable_pi_apply (1 : ℕ)) hψ
    exact this
  have hmF₃ : Measurable F₃ := (measurable_pi_apply (1 : ℕ)).comp hY₀m
  have hmG : Measurable (fun ξ => (F₁ ξ, F₂ ξ)) := hψ.comp (measurable_pi_iff.2 fun k => hmX k)
  have hsets : (fun ξ : ℤ → Step => shiftSeq ξ 0) ⁻¹'
        ({ζ | (fun s : Fin (ℓ + 1) => dlt X ζ j s) ∈ T} ∩ {ζ | busLim X ζ ((j + 1 : ℕ) : ℤ) ∈ S1} ∩
          {ζ | busLimY X ζ 1 ∈ S3}) =
      F₃ ⁻¹' S3 ∩ (fun ξ => (F₁ ξ, F₂ ξ)) ⁻¹' (S1 ×ˢ T) := by
    ext ξ; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod]; tauto
  rw [hsets, hIY.measure_inter_preimage_eq_mul S3 (S1 ×ˢ T) (MeasurableSet.of_discrete)
    (MeasurableSet.of_discrete)]
  have hsets2 : (fun ξ => (F₁ ξ, F₂ ξ)) ⁻¹' (S1 ×ˢ T) = F₁ ⁻¹' S1 ∩ F₂ ⁻¹' T := by
    ext ξ; simp [Set.mem_prod]
  rw [hsets2, hG.measure_inter_preimage_eq_mul S1 T (MeasurableSet.of_discrete) (MeasurableSet.of_discrete)]
  have key : ∀ a b c : ENNReal, a * (b * c) = c * b * a := fun a b c => by ring
  exact key _ _ _

end BipolarUniversality.FuncEq

end
