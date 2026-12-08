/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.Prop46

/-!
# Corollary 4.8 (proof)

`X(0) - X(-1) = A + B` with `A = Y(0) - Y(J)`, `B = Y(J) - X(-1)` (`Y(0) = X(0) = 0` a.s.); by Proposition 4.6
(`prop_4_6_proof`, with the canonical `Y₁ = busLimZ`) `A` and `B` are independent under `cond lawZ E` with the
laws of `-Y(J)` and `X(j+1) - X(0) = X(j+1)` under `lawZ`; hence the conditional law of `A + B` is the image
of `lawZ ⊗ lawZ` under `(ξ, ξ') ↦ -Y ξ J + X ξ' (j+1)`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver
  BipolarBusemann.Infrastructure.Walk BipolarBusemann.Internal.Walk MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Corollary 4.8. For `i ≥ k ≥ 1`, `j ≥ 0` with `ν(-i,j) > 0`: conditionally on `E^k_{ij}` (on which `(A,B) = (i+1-k, j+1)`),
`𝒳(0) - 𝒳(-1) =ᵈ -𝒴'(i+1-k) + 𝒳'(j+1)` with `𝒴', 𝒳'` independent copies of `𝒴`, `𝒳`. -/
theorem cor_4_8_proof (W : Weights) (xdp : XDPKind) (X : (ℤ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hBX : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp Set.univ (Set.mem_univ 0) (shiftSeq ξ 0)
      (xk (shiftSeq ξ 0)) (fun k => X ξ k.1))
    (Y : (ℤ → Step) → ℕ → ℤ) (hY : Measurable Y)
    (hBY : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => yVtx (shiftSeq ξ 0) k.toNat) (fun k => Y ξ k.1.toNat))
    (k i j : ℕ) (hk : 1 ≤ k) (hki : k ≤ i) (hν : 0 < W.nuMass (Step.face i j)) :
    (cond W.lawZ (EEvent k i j)).map (fun ξ => X ξ 0 - X ξ (-1)) =
      (W.lawZ.prod W.lawZ).map
        (fun p : (ℤ → Step) × (ℤ → Step) => -(Y p.1 (i + 1 - k)) + X p.2 (j + 1)) :=
  by
  have hE := measurableSet_EEvent k i j hk hki
  have : IsProbabilityMeasure W.lawZ :=
    show IsProbabilityMeasure (Measure.infinitePi _) from inferInstance
  have hpos : W.lawZ (EEvent k i j) ≠ 0 := by
    rw [prop_4_5_proof W k i j hk hki]
    refine ENNReal.div_ne_zero.2 ⟨hν.ne', ?_⟩
    rw [nuMass_east]
    exact c_ne_top W
  have : IsProbabilityMeasure (cond W.lawZ (EEvent k i j)) := cond_isProbabilityMeasure hpos
  set μE := cond W.lawZ (EEvent k i j) with hμE
  set J := i + 1 - k with hJ
  have hY₁m : Measurable fun (ξ : ℤ → Step) (k : ℕ) => busLimZ xdp (shiftSeq ξ 0) k :=
    measurable_busLimZ_shift xdp 0
  have hBZ : ∀ᵐ ξ ∂W.lawZ, BusemannAlong xdp (Set.Ici 0) (Set.mem_Ici.2 le_rfl) (shiftSeq ξ 0)
      (fun k => zVtx (shiftSeq ξ 0) k.toNat) (fun k => busLimZ xdp (shiftSeq ξ 0) k.1.toNat) :=
    (prop18_z_unconditional W xdp).mono fun ξ h => h.2
  obtain ⟨hind, hI1, hI2, -⟩ := prop_4_6_proof W xdp X hX hBX Y hY hBY
    (fun ξ k => busLimZ xdp (shiftSeq ξ 0) k) hY₁m hBZ k i j hk hki hν
  have hXe := ae_X_eq W xdp X hBX
  have hYe := ae_Y_eq W xdp Y hBY
  have hmX : ∀ m : ℤ, Measurable fun ξ => X ξ m := fun m => (measurable_pi_apply m).comp hX
  have hmY : ∀ m : ℕ, Measurable fun ξ => Y ξ m := fun m => (measurable_pi_apply m).comp hY
  have hm1 : Measurable fun ξ => Y ξ 0 - Y ξ J := (hmY 0).sub (hmY J)
  have hm2 : Measurable fun ξ => Y ξ J - X ξ (-1) := (hmY J).sub (hmX (-1))
  -- the sum decomposition
  have hsum : ∀ᵐ ξ ∂W.lawZ, X ξ 0 - X ξ (-1) = (Y ξ 0 - Y ξ J) + (Y ξ J - X ξ (-1)) := by
    filter_upwards [hXe, hYe] with ξ hx hy
    rw [hx 0, hy 0, busLim_zero, busLimY_zero]; ring
  have hsum' : ∀ᵐ ξ ∂μE, X ξ 0 - X ξ (-1) = (Y ξ 0 - Y ξ J) + (Y ξ J - X ξ (-1)) :=
    ae_cond_of_ae_imp W.lawZ hE (hsum.mono fun ξ h _ => h)
  have hpair : Measurable fun ξ => (Y ξ 0 - Y ξ J, Y ξ J - X ξ (-1)) := hm1.prodMk hm2
  have hind01 : IndepFun (fun ξ => Y ξ 0 - Y ξ J) (fun ξ => Y ξ J - X ξ (-1)) μE :=
    hind.indepFun (show (0 : Fin 3) ≠ 1 by decide)
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).1 hind01
  -- left-hand side
  have hL : μE.map (fun ξ => X ξ 0 - X ξ (-1)) =
      ((μE.map (fun ξ => Y ξ 0 - Y ξ J)).prod (μE.map (fun ξ => Y ξ J - X ξ (-1)))).map
        (fun p : ℤ × ℤ => p.1 + p.2) := by
    rw [← hprod, Measure.map_map (show Measurable (fun p : ℤ × ℤ => p.1 + p.2) from
      measurable_fst.add measurable_snd) hpair]
    exact Measure.map_congr (hsum'.mono fun ξ h => h)
  have hfa : (fun ξ => Y ξ 0 - Y ξ J) =ᵐ[W.lawZ] fun ξ => -(Y ξ J) := by
    filter_upwards [hYe] with ξ hy
    beta_reduce; rw [hy 0, busLimY_zero]; ring
  have hfb : (fun ξ => X ξ ((j : ℤ) + 1) - X ξ 0) =ᵐ[W.lawZ] fun ξ => X ξ ((j : ℤ) + 1) := by
    filter_upwards [hXe] with ξ hx
    beta_reduce; rw [hx 0, busLim_zero]; ring
  rw [hL, hI1.map_eq, hI2.map_eq, Measure.map_congr hfa, Measure.map_congr hfb,
    Measure.map_prod_map W.lawZ W.lawZ (f := fun ξ => -(Y ξ J))
      (g := fun ξ => X ξ ((j : ℤ) + 1)) ((hmY J).neg) (hmX _),
    Measure.map_map (show Measurable (fun p : ℤ × ℤ => p.1 + p.2) from
      measurable_fst.add measurable_snd) (Measurable.prodMap (f := fun ξ => -(Y ξ J)) (g := fun ξ => X ξ ((j : ℤ) + 1))
        (hmY J).neg (hmX _))]
  rfl

end BipolarUniversality.FuncEq

end
