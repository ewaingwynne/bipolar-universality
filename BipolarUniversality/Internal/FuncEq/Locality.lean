/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.StageTau
public import BipolarUniversality.Internal.FuncEq.ReachClosed
public import BipolarUniversality.Internal.FuncEq.LeftBoundary
public import BipolarBusemann.Internal.Section4.ContainPath

/-!
# Locality: distances from `x_{-1}`, `y_J` agree in `M_{0,∞}` and `M_{τ,∞}` (packet P2)

Instances of the generic reach-closed comparison `ReachClosedFrom` (`ReachClosed.lean`) for the
Route X carriers.  All carriers are named: plane quivers `PlaneSubV ξ {t | 0 ≤ t}` (`= M_{0,∞}`),
`PlaneSubV ξ {t | (m : ℤ) ≤ t}` (`= M_{m,∞}`), and the half-plane quivers `HalfPlane (shiftSeq ξ a)`,
which are bridged to the plane quivers at fixed `a` by `halfToPlane_dist_eq` (`ContainQEmb.lean`).

* `FutureOnlyFrom ξ n v`: every arrow of `M_{0,∞}` leaving a vertex reachable from `v` has time `≥ n`.
* `ae_futureOnlyFrom_xk`: a.s. `FutureOnlyFrom ξ τ_k (x_k)` (from `contain_arrows`, BG25 Lemma 5.2).
* `FutureOnlyFrom.reachClosed`, `.plane_dist_eq`, `.plane_fin_eq`: the inclusion `M_{n,∞} ⊂ M_{0,∞}` of plane
  quivers is reach-closed from `v`, so `XDP`/`fin?` from vertices reachable from `v` agree.
* `half_dist_eq_of_futureOnlyFrom`, `half_fin_eq_of_futureOnlyFrom`: half-plane form, for used
  vertex ids `a, a'` with `SamePlaneVtx` (same plane vertex).
* `ae_locality_E`: on `E^k_{ij}` the vertices `x_{-1} = x'_0` and `y_J = x'_{j+1}` (P0) satisfy
  `FutureOnlyFrom ξ τ`; `y_J` and all `z_t` are reachable from `x_{-1}` (`LeftBoundary.lean`).
* `reachClosed_one`, `dist_eq_one`, `fin_eq_one`, `half_dist_eq_one` (for P7): distances from
  `v ≠ x_0` agree in `M_{0,∞}` and `M_{1,∞}`; `x_0` has no incoming arrow (`source_no_in`).
-/

@[expose] public section
noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver

/-- The identity map from the plane quiver of the times in `E` to the one of the times in `E'`. -/
def planeCast (ξ : ℤ → Step) (E E' : Set ℤ) (v : PlaneSubV ξ E) : PlaneSubV ξ E' := v

theorem reachClosed_planeCast {ξ : ℤ → Step} {E E' : Set ℤ} (hsub : E ⊆ E') (v : PlaneSubV ξ E)
    (hl : ∀ c d : PlaneSubV ξ E', Nonempty (Path (planeCast ξ E E' v) c) → ∀ j : c ⟶ d, j.1 ∈ E) :
    ReachClosedFrom (planeCast ξ E E') v := by
  have hmap : ∀ x y : PlaneSubV ξ E, Nonempty (x ⟶ y) →
      Nonempty (planeCast ξ E E' x ⟶ planeCast ξ E E' y) :=
    fun x y ⟨j⟩ => ⟨⟨j.1, hsub j.2.1, j.2.2⟩⟩
  refine ⟨fun x y h => h, hmap, fun b ⟨p⟩ d ⟨j⟩ => ?_⟩
  obtain ⟨q, -⟩ := exists_mapPath_of_arrows hmap p
  exact ⟨d, rfl, ⟨⟨j.1, hl _ d ⟨q⟩ j, j.2.2⟩⟩⟩


/-- Every arrow of the plane quiver `M_{0,∞}` (times `≥ 0`) leaving a vertex reachable from `v` has
time `≥ n`. -/
def FutureOnlyFrom (ξ : ℤ → Step) (n : ℕ) (v : PlaneSubV ξ {t : ℤ | 0 ≤ t}) : Prop :=
  ∀ c d : PlaneSubV ξ {t : ℤ | 0 ≤ t}, Nonempty (Path v c) → ∀ j : c ⟶ d, (n : ℤ) ≤ j.1

theorem arrow_time_eq {ξ : ℤ → Step} {a b : HalfPlane (shiftSeq ξ 0)} (e : a ⟶ b) {j0 : ℕ}
    (hj : e.1 = lamId (shiftSeq ξ 0) j0) : (halfArrowFwd ξ 0 e).1 = (j0 : ℤ) := by
  have h := (arrow_data e).choose_spec.1
  have : (arrow_data e).choose = j0 := KState.lamId_inj _ (h.symm.trans hj)
  change (0 : ℤ) + (((arrow_data e).choose : ℕ) : ℤ) = _
  rw [this]; simp

/-- Arrow-level containment in the half-plane quiver gives `FutureOnlyFrom` in the plane quiver. -/
theorem futureOnlyFrom_of_contain {ξ : ℤ → Step} {n v : ℕ} (hv : IsUsedId (shiftSeq ξ 0) v)
    (hc : ∀ c d : HalfPlane (shiftSeq ξ 0), Nonempty (Path (hpOf (shiftSeq ξ 0) v) c) →
      ∀ e : c ⟶ d, ∃ j : ℕ, e.1 = lamId (shiftSeq ξ 0) j ∧ n ≤ j) :
    FutureOnlyFrom ξ n (planeVtxOf ξ 0 v) := by
  intro c d ⟨q⟩ j
  let em := halfToPlaneQEmb (halfToPlaneAt ξ 0)
  obtain ⟨b, hb, p, -⟩ := em.lift_path (⟨v, hv⟩ : UsedHP (shiftSeq ξ 0)) q
  subst hb
  obtain ⟨b', hb'⟩ := em.surj_inc d ⟨_, Or.inr ⟨j⟩⟩
  subst hb'
  let e0 := (em.hom b b').symm j
  have hp' : Nonempty (Path (hpOf (shiftSeq ξ 0) v) b.1) :=
    ⟨(usedHPEmbHalf (shiftSeq ξ 0)).mapPath p⟩
  obtain ⟨j0, h1, h2⟩ := hc b.1 b'.1 hp' e0
  have : (em.hom b b' e0) = j := (em.hom b b').apply_symm_apply j
  rw [← this]
  have h3 := arrow_time_eq (ξ := ξ) e0 h1
  exact h3 ▸ (by exact_mod_cast h2)


/-- **Locality at `x_k`.**  Almost surely, for every `k` with `τ_k = n` and `x_k = v`, every arrow of the
plane quiver `M_{0,∞}` leaving a vertex reachable from `x_k` has time `≥ n`. -/
theorem ae_futureOnlyFrom_xk (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ (k : ℤ) (n v : ℕ), tauK (shiftSeq ξ 0) k = some n →
      xk (shiftSeq ξ 0) k = some v → FutureOnlyFrom ξ n (planeVtxOf ξ 0 v) := by
  filter_upwards [contain_arrows W] with ξ h k n v hn hv
  obtain ⟨v', hv', hnv, -⟩ := tauK_spec hn
  have : v = v' := Option.some.inj (hv.symm.trans hv')
  subst this
  refine futureOnlyFrom_of_contain ⟨n, false, hnv⟩ fun c d hc e => ?_
  obtain ⟨j, h1, h2, -⟩ := h k n v hn hv c d hc e
  exact ⟨j, h1, h2⟩

namespace FutureOnlyFrom

variable {ξ : ℤ → Step} {n : ℕ} {v : PlaneSubV ξ {t : ℤ | 0 ≤ t}}

/-- Reachable vertices inherit locality. -/
theorem of_pathReach (h : FutureOnlyFrom ξ n v) {c : PlaneSubV ξ {t : ℤ | 0 ≤ t}}
    (hc : Nonempty (Path v c)) : FutureOnlyFrom ξ n c := by
  intro c' d ⟨q⟩ j
  obtain ⟨p⟩ := hc
  exact h c' d ⟨p.comp q⟩ j

/-- The inclusion `M_{n,∞} ⊂ M_{0,∞}` of plane quivers is reach-closed from `v`. -/
theorem reachClosed (h : FutureOnlyFrom ξ n v) :
    ReachClosedFrom (planeCast ξ {t : ℤ | (n : ℤ) ≤ t} {t : ℤ | 0 ≤ t})
      (planeCast ξ {t : ℤ | 0 ≤ t} {t : ℤ | (n : ℤ) ≤ t} v) :=
  reachClosed_planeCast (E := {t : ℤ | (n : ℤ) ≤ t}) (E' := {t : ℤ | 0 ≤ t})
    (fun t (ht : (n : ℤ) ≤ t) => (le_trans (Nat.cast_nonneg n) ht : (0 : ℤ) ≤ t))
    (planeCast ξ {t : ℤ | 0 ≤ t} {t : ℤ | (n : ℤ) ≤ t} v) h

/-- Distances in `M_{0,∞}` and `M_{n,∞}` (plane quivers) from a vertex reachable from `v` agree. -/
theorem plane_dist_eq (h : FutureOnlyFrom ξ n v) (X : XDPKind) {c : PlaneSubV ξ {t : ℤ | 0 ≤ t}}
    (hc : Nonempty (Path v c)) (w : Vtx ξ) :
    XDPKind.dist (V := PlaneSubV ξ {t : ℤ | 0 ≤ t}) X c w =
      XDPKind.dist (V := PlaneSubV ξ {t : ℤ | (n : ℤ) ≤ t}) X c w := by
  have hr := h.reachClosed
  have hc' : Nonempty (Path (planeCast ξ {t : ℤ | 0 ≤ t} {t : ℤ | (n : ℤ) ≤ t} v)
      (planeCast ξ {t : ℤ | 0 ≤ t} {t : ℤ | (n : ℤ) ≤ t} c)) := by
    obtain ⟨q⟩ := hc
    obtain ⟨b, hb, p, -⟩ := hr.lift_path q
    subst hb
    exact ⟨p⟩
  exact hr.dist_eq_of_reach X (b := planeCast ξ {t : ℤ | 0 ≤ t} {t : ℤ | (n : ℤ) ≤ t} c) hc' w


theorem plane_fin_eq (h : FutureOnlyFrom ξ n v) (X : XDPKind) {c : PlaneSubV ξ {t : ℤ | 0 ≤ t}}
    (hc : Nonempty (Path v c)) (w : Vtx ξ) :
    XDPKind.fin? (V := PlaneSubV ξ {t : ℤ | 0 ≤ t}) X c w =
      XDPKind.fin? (V := PlaneSubV ξ {t : ℤ | (n : ℤ) ≤ t}) X c w := by
  unfold XDPKind.fin?
  rw [h.plane_dist_eq X hc w]

end FutureOnlyFrom

/-- The data of a pair of used vertex ids of `M_{0,∞}` and `M_{m,∞}` describing the same plane
vertex. -/
def SamePlaneVtx (ξ : ℤ → Step) (m : ℕ) (a : HalfPlane (shiftSeq ξ 0))
    (a' : HalfPlane (shiftSeq ξ (m : ℤ))) : Prop :=
  IsUsedId (shiftSeq ξ 0) a ∧ IsUsedId (shiftSeq ξ (m : ℤ)) a' ∧
    (planeVtxOf ξ (m : ℤ) a' : Vtx ξ) = (planeVtxOf ξ 0 a : Vtx ξ)

theorem samePlaneVtx_target {ξ : ℤ → Step} {m : ℕ} {b : HalfPlane (shiftSeq ξ 0)}
    {b' : HalfPlane (shiftSeq ξ (m : ℤ))} (h : SamePlaneVtx ξ m b b') :
    IsUsedId (shiftSeq ξ 0) b ∧ IsUsedId (shiftSeq ξ (m : ℤ)) b' := ⟨h.1, h.2.1⟩

/-- Half-plane form from a plane-level comparison at the base point. -/
theorem half_dist_eq_of_plane {ξ : ℤ → Step} {m : ℕ} {a b : HalfPlane (shiftSeq ξ 0)}
    {a' b' : HalfPlane (shiftSeq ξ (m : ℤ))} (ha : SamePlaneVtx ξ m a a')
    (hb : SamePlaneVtx ξ m b b') (X : XDPKind)
    (h2 : XDPKind.dist (V := PlaneSubV ξ {t : ℤ | 0 ≤ t}) X (planeVtxOf ξ 0 a) (planeVtxOf ξ 0 b) =
      XDPKind.dist (V := PlaneSubV ξ {t : ℤ | (m : ℤ) ≤ t}) X
        (planeVtxOf ξ 0 a) (planeVtxOf ξ 0 b)) :
    XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X a b =
      XDPKind.dist (V := HalfPlane (shiftSeq ξ (m : ℤ))) X a' b' := by
  have e0 := halfToPlane_dist_eq (halfToPlaneAt ξ 0) X a b ha.1 hb.1
  have e1 := halfToPlane_dist_eq (halfToPlaneAt ξ (m : ℤ)) X a' b' ha.2.1 hb.2.1
  have key : ∀ (x y x' y' : Vtx ξ), x = x' → y = y' →
      XDPKind.dist (V := PlaneSubV ξ {t : ℤ | (m : ℤ) ≤ t}) X x y =
        XDPKind.dist (V := PlaneSubV ξ {t : ℤ | (m : ℤ) ≤ t}) X x' y' := by
    intro x y x' y' h1 h2; subst h1 h2; rfl
  have e3 := key _ _ _ _ ha.2.2.symm hb.2.2.symm
  exact e0.trans (h2.trans (e3.trans e1.symm))

/-- **Locality, half-plane form.**  If from `a` (in `M_{0,∞}`, `= a'` in `M_{m,∞}`) every arrow of
`M_{0,∞}` has time `≥ m`, then `XDP` from `a` to any vertex `b` of `M_{0,∞}` equals `XDP` from `a'` to
the corresponding vertex `b'` of `M_{m,∞}`. -/
theorem half_dist_eq_of_futureOnlyFrom {ξ : ℤ → Step} {m : ℕ} {a b : HalfPlane (shiftSeq ξ 0)}
    {a' b' : HalfPlane (shiftSeq ξ (m : ℤ))} (hfa : FutureOnlyFrom ξ m (planeVtxOf ξ 0 a))
    (ha : SamePlaneVtx ξ m a a') (hb : SamePlaneVtx ξ m b b') (X : XDPKind) :
    XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X a b =
      XDPKind.dist (V := HalfPlane (shiftSeq ξ (m : ℤ))) X a' b' :=
  half_dist_eq_of_plane ha hb X (hfa.plane_dist_eq X (c := planeVtxOf ξ 0 a) ⟨.nil⟩ _)

theorem half_fin_eq_of_futureOnlyFrom {ξ : ℤ → Step} {m : ℕ} {a b : HalfPlane (shiftSeq ξ 0)}
    {a' b' : HalfPlane (shiftSeq ξ (m : ℤ))} (hfa : FutureOnlyFrom ξ m (planeVtxOf ξ 0 a))
    (ha : SamePlaneVtx ξ m a a') (hb : SamePlaneVtx ξ m b b') (X : XDPKind) :
    XDPKind.fin? (V := HalfPlane (shiftSeq ξ 0)) X a b =
      XDPKind.fin? (V := HalfPlane (shiftSeq ξ (m : ℤ))) X a' b' := by
  unfold XDPKind.fin?
  rw [half_dist_eq_of_futureOnlyFrom hfa ha hb X]

/-- A half-plane path maps to a plane path (`λ_k ↦ λ_k`). -/
theorem planePath_of_halfPath {ξ : ℤ → Step} {a b : HalfPlane (shiftSeq ξ 0)} (p : Path a b) :
    Nonempty (Path (planeVtxOf ξ 0 a : PlaneSubV ξ {t : ℤ | 0 ≤ t})
      (planeVtxOf ξ 0 b : PlaneSubV ξ {t : ℤ | 0 ≤ t})) := by
  induction p with
  | nil => exact ⟨.nil⟩
  | cons p e ih =>
    obtain ⟨q⟩ := ih
    exact ⟨q.cons (halfArrowFwd ξ 0 e)⟩

/-- Locality propagates along half-plane paths. -/
theorem FutureOnlyFrom.of_halfReach {ξ : ℤ → Step} {m : ℕ} {a b : HalfPlane (shiftSeq ξ 0)}
    (h : FutureOnlyFrom ξ m (planeVtxOf ξ 0 a)) (p : Path a b) :
    FutureOnlyFrom ξ m (planeVtxOf ξ 0 b) :=
  h.of_pathReach (planePath_of_halfPath p)

/-- Vertices of a leftmost path are reachable from its starting vertex. -/
theorem reach_leftVtx (ζ : ℕ → Step) (v : ℕ) :
    ∀ (t w : ℕ), leftVtxHalf ζ v t = some w → Nonempty (Path (hpOf ζ v) (hpOf ζ w)) := by
  intro t
  induction t with
  | zero =>
    intro w hw
    have : v = w := Option.some.inj hw
    subst this; exact ⟨.nil⟩
  | succ t ih =>
    intro w hw
    simp only [leftVtxHalf] at hw
    obtain ⟨u, hu, hw'⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨e, he, hw''⟩ := Option.bind_eq_some_iff.mp hw'
    obtain ⟨hact, htail⟩ := leftOutHalf_spec _ he
    obtain ⟨p⟩ := ih u hu
    exact ⟨p.cons ⟨e, hact, htail, hw''⟩⟩


/-- **Locality on `E^k_{ij}`** (P2).  Almost surely, on `E^k_{ij}` (with `n = τ - 1`):
the vertices `x_{-1}` and `y_J` of `M_{0,∞}` are the vertices `x'_0`, `x'_{j+1}` of `M_{τ,∞}`
(same plane vertex, used ids), and every arrow of `M_{0,∞}` leaving a vertex reachable from `x_{-1}`
or from `y_J` has time `≥ τ`; in particular `FutureOnlyFrom` holds at `x_{-1}`, `y_J` and all `z_t`.
Distances from these vertices agree in `M_{0,∞}` and `M_{τ,∞}`
(`half_dist_eq_of_futureOnlyFrom`, `half_fin_eq_of_futureOnlyFrom`). -/
theorem ae_locality_E (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, ∀ k i j : ℕ, 1 ≤ k → k ≤ i → ξ ∈ BipolarUniversality.EEvent k i j →
      ∃ n : ℕ, tauNeg ξ = ((n + 1 : ℕ) : ℕ∞) ∧
        (∃ a a' : ℕ, xk (shiftSeq ξ 0) (-1) = some a ∧
          xk (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) 0 = some a' ∧ SamePlaneVtx ξ (n + 1) a a' ∧
          FutureOnlyFrom ξ (n + 1) (planeVtxOf ξ 0 a)) ∧
        (∃ b b' : ℕ, yVtx (shiftSeq ξ 0) (i + 1 - k) = some b ∧
          xk (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) ((j + 1 : ℕ) : ℤ) = some b' ∧
          SamePlaneVtx ξ (n + 1) b b' ∧ FutureOnlyFrom ξ (n + 1) (planeVtxOf ξ 0 b)) ∧
        (∀ t c : ℕ, zVtx (shiftSeq ξ 0) t = some c → FutureOnlyFrom ξ (n + 1) (planeVtxOf ξ 0 c)) := by
  filter_upwards [ae_stageTau W, ae_futureOnlyFrom_xk W] with ξ ⟨hL, hR, hE⟩ hFut k i j hk hki hξ
  obtain ⟨n, hpos, hLn, hz, ht⟩ := hE k i j hk hki hξ
  have hxk := xk_neg_one_eq hL hk hpos hLn hz
  have hFO := hFut (-1) (n + 1) _ hxk.2 hxk.1
  have hreach := reach_xneg_yJ hk hki hpos hLn hz hR
  refine ⟨n, ht, ?_, ?_, ?_⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := plane_xprime_zero_eq ξ hL hk hpos hLn hz
    have ha' := Option.some.inj (ha.symm.trans (xk_zero _))
    have hb' := Option.some.inj (hb.symm.trans hxk.1)
    subst ha' hb'
    exact ⟨_, _, hb, ha, ⟨⟨n + 1, false, rfl⟩, ⟨0, false, rfl⟩, hab⟩, hFO⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := plane_xprime_succ_eq ξ hL hR hk hki hpos hLn hz
    have hb' := Option.some.inj (hb.symm.trans (yVtx_J_eq hL hR hk hki hpos hLn hz))
    have ha' : xk (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) ((j + 1 : ℕ) : ℤ) =
        some (endId (shiftSeq ξ ((n + 1 : ℕ) : ℤ))
          (eta (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) (j + 1)) false) := by
      rw [shiftSeq_natCast]
      exact xk_pos (hR_shiftN hR (n + 1)) (by omega)
    have ha'' := Option.some.inj (ha.symm.trans ha')
    subst hb' ha''
    exact ⟨_, _, hb, ha, ⟨⟨n, true, rfl⟩, ⟨_, false, rfl⟩, hab⟩,
      hFO.of_halfReach (by simpa [hxk.1] using hreach.some)⟩
  · intro t c hc
    have h1 := xWest_one_eq hL hk hpos hLn hz
    unfold zVtx at hc
    rw [h1, Option.bind_some] at hc
    exact hFO.of_halfReach (reach_leftVtx _ _ t c hc).some


/-- The root vertex `x_0 = λ_0^-` of the plane map (the glue class of `(0, false)`). -/
def rootVtx (ξ : ℤ → Step) : Vtx ξ := Quot.mk (Glue ξ) (0, false)

theorem endId_zero_false (ζ : ℕ → Step) : endId ζ 0 false = 0 := by
  simp [endId, stageN, KState.init, KState.active, KState.edge]

/-- `x_0` has no incoming arrow in `M_{0,∞}`: a path ending at `x_0` is trivial. -/
theorem path_to_root {ξ : ℤ → Step} {v : PlaneSubV ξ {t : ℤ | 0 ≤ t}}
    (p : Path v (rootVtx ξ : PlaneSubV ξ {t : ℤ | 0 ≤ t})) : v = rootVtx ξ := by
  cases p with
  | nil => rfl
  | cons p j =>
    exfalso
    obtain ⟨hj0, -, hj2⟩ := j.2
    have hj : (0 : ℤ) + (j.1.toNat : ℤ) = j.1 := by have : (0 : ℤ) ≤ j.1 := hj0; omega
    have h := (quot_eq_iff_endId ξ 0 j.1.toNat 0 true false).1 (by
      rw [hj]; exact hj2)
    rw [endId_zero_false] at h
    exact source_no_in (shiftSeq ξ 0) (e := lamId (shiftSeq ξ 0) j.1.toNat) ⟨_, rfl⟩
      (by rw [edgeEnd_lamId, h])


/-- **`M_{1,∞} ⊂ M_{0,∞}` from any vertex `v ≠ x_0`.**  The only arrow of time `< 1` is `λ_0`, whose
tail is `x_0`, and `x_0` is not reachable from `v ≠ x_0`. -/
theorem reachClosed_one {ξ : ℤ → Step} {v : Vtx ξ} (hv : v ≠ rootVtx ξ) :
    ReachClosedFrom (planeCast ξ {t : ℤ | (1 : ℤ) ≤ t} {t : ℤ | 0 ≤ t}) (v : PlaneSubV ξ {t : ℤ | (1 : ℤ) ≤ t}) := by
  refine reachClosed_planeCast (E := {t : ℤ | (1 : ℤ) ≤ t}) (E' := {t : ℤ | 0 ≤ t})
    (fun t (ht : (1 : ℤ) ≤ t) => (by omega : (0 : ℤ) ≤ t))
    (v : PlaneSubV ξ {t : ℤ | (1 : ℤ) ≤ t}) ?_
  intro c d ⟨p⟩ j
  by_contra hj
  have hj0 : j.1 = 0 := by
    have h1 : (0 : ℤ) ≤ j.1 := j.2.1
    have h2 : ¬ (1 : ℤ) ≤ j.1 := hj
    omega
  have hc : c = rootVtx ξ := by
    have := j.2.2.1
    rw [hj0] at this
    exact this.symm
  subst hc
  exact hv (path_to_root p)

/-- Distances from `v ≠ x_0` agree in `M_{0,∞}` and `M_{1,∞}` (plane quivers), for every target. -/
theorem dist_eq_one {ξ : ℤ → Step} {v : Vtx ξ} (hv : v ≠ rootVtx ξ) (X : XDPKind) (w : Vtx ξ) :
    XDPKind.dist (V := PlaneSubV ξ {t : ℤ | 0 ≤ t}) X v w =
      XDPKind.dist (V := PlaneSubV ξ {t : ℤ | (1 : ℤ) ≤ t}) X v w :=
  (reachClosed_one hv).dist_eq X w

theorem fin_eq_one {ξ : ℤ → Step} {v : Vtx ξ} (hv : v ≠ rootVtx ξ) (X : XDPKind) (w : Vtx ξ) :
    XDPKind.fin? (V := PlaneSubV ξ {t : ℤ | 0 ≤ t}) X v w =
      XDPKind.fin? (V := PlaneSubV ξ {t : ℤ | (1 : ℤ) ≤ t}) X v w :=
  (reachClosed_one hv).fin_eq X w


/-- **First-step comparison, half-plane form** (P7): distances in `M_{1,∞}` and `M_{0,∞}` agree from any
vertex other than `x_0`. -/
theorem half_dist_eq_one {ξ : ℤ → Step} {a b : HalfPlane (shiftSeq ξ 0)}
    {a' b' : HalfPlane (shiftSeq ξ ((1 : ℕ) : ℤ))} (ha : SamePlaneVtx ξ 1 a a')
    (hb : SamePlaneVtx ξ 1 b b') (hne : (planeVtxOf ξ 0 a : Vtx ξ) ≠ rootVtx ξ) (X : XDPKind) :
    XDPKind.dist (V := HalfPlane (shiftSeq ξ 0)) X a b =
      XDPKind.dist (V := HalfPlane (shiftSeq ξ ((1 : ℕ) : ℤ))) X a' b' :=
  half_dist_eq_of_plane ha hb X (dist_eq_one hne X _)

theorem half_fin_eq_one {ξ : ℤ → Step} {a b : HalfPlane (shiftSeq ξ 0)}
    {a' b' : HalfPlane (shiftSeq ξ ((1 : ℕ) : ℤ))} (ha : SamePlaneVtx ξ 1 a a')
    (hb : SamePlaneVtx ξ 1 b b') (hne : (planeVtxOf ξ 0 a : Vtx ξ) ≠ rootVtx ξ) (X : XDPKind) :
    XDPKind.fin? (V := HalfPlane (shiftSeq ξ 0)) X a b =
      XDPKind.fin? (V := HalfPlane (shiftSeq ξ ((1 : ℕ) : ℤ))) X a' b' := by
  unfold XDPKind.fin?
  rw [half_dist_eq_one ha hb hne X]

end BipolarUniversality.FuncEq
end
