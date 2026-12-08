module

public import BipolarBusemann.Internal.Section4.ContainRing
public import BipolarBusemann.Internal.Transport.MirrorFace
public import BipolarBusemann.Internal.Boundary.TD
public import BipolarBusemann.Internal.Section4.BetaPn

/-!
# Lemma 5.3, Step 2a: the rotation at a vertex and the mirror time map

* `ring_exists_RF`: the counterclockwise successor relation `N` on the darts at a vertex of `M_{-∞,∞}`
  (`ring_exists_R` of bipolar-busemann, same construction) with the additional clause that `N` is a partial
  function (a dart at an interior vertex of a stage determines its stage dart).
* `tm_lt_of_out`: for a mirror plane isomorphism `I` with a face map, the time map `I.tm` reverses the
  time order of the outgoing edges at a vertex: if `λ_t^- = λ_{t'}^-` and `t < t'` then
  `I.tm t' < I.tm t`.  Indeed the outgoing darts at a vertex form one block of the rotation, starting at the
  rightmost outgoing edge; along it the left face `f` of `λ_t` is the right face of its successor `λ_{t'}`,
  so `t < f ≤ t'` (`faceLeftOf_gt`, `faceRightOf_le`), while in the mirror map `f` is the right face of
  `I.tm t` and the left face of `I.tm t'`, so `I.tm t' < fm f ≤ I.tm t`.

This is the only place where the paper's "`λ'_s` is the rightmost outgoing edge of `x'_0`" (proof of
Lemma 5.3, Step 2a) is used: the outgoing edges of `x_0` in `M_{0,∞}` are sent to edges of mirror time `≤ 0`.
-/

@[expose] public section

namespace BipolarUniversality.Lemma53

open BipolarBusemann BipolarBusemann.KState Relation BipolarBusemann.Internal.LocalLimit.Ball
  BipolarBusemann.Internal.LocalLimit.Exhaust

/-- `ring_exists_R` with one more clause: the successor relation is a partial function. -/
theorem ring_exists_RF {ξ : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) (j : ℤ) (σ : Bool) :
    ∃ N : ℤ × Bool → ℤ × Bool → Prop,
      (∀ d d', N d d' → Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (j, σ) ∧
          Quot.mk (Glue ξ) d' = Quot.mk (Glue ξ) (j, σ) ∧
          ∃ f, dartLeftFace ξ d = some f ∧ dartRightFace ξ d' = some f) ∧
      (∀ d d', Quot.mk (Glue ξ) d = Quot.mk (Glue ξ) (j, σ) →
          Quot.mk (Glue ξ) d' = Quot.mk (Glue ξ) (j, σ) → ReflTransGen N d d') ∧
      (∀ d d', N d d' → d.2 = true → d'.2 = false → rightOutPlane ξ j σ = some d'.1) ∧
      (∀ d d' d'', N d d' → N d d'' → d' = d'') := by
  obtain ⟨a₀, k₀, h1, h2, hint⟩ := hV j σ
  have hjk : (j - a₀).toNat ≤ k₀ := by omega
  have hs : Good (stage ξ a₀ k₀) := good_stage ξ a₀ k₀
  set rot := (kmapCM (stage ξ a₀ k₀) hs).rot with hrot
  have hrv : ∀ D : Fin (2 * (stage ξ a₀ k₀).E.length),
      (stage ξ a₀ k₀).vt (rot D).1 = (stage ξ a₀ k₀).vt D.1 := fun D => Good.vt_rot hs D
  refine ⟨fun d d' => ∃ D : Fin (2 * (stage ξ a₀ k₀).E.length),
    (stage ξ a₀ k₀).vt D.1 = endId (shiftSeq ξ a₀) (j - a₀).toNat σ ∧
      d = stageDart ξ a₀ k₀ D.1 ∧ d' = stageDart ξ a₀ k₀ (rot D).1, ?_, ?_, ?_, ?_⟩
  · rintro d d' ⟨D, hDv, rfl, rfl⟩
    have hDv' : (stage ξ a₀ k₀).vt (rot D).1 = endId (shiftSeq ξ a₀) (j - a₀).toNat σ :=
      (hrv D).trans hDv
    refine ⟨stageDart_vtx h1 hint D.2 hDv, stageDart_vtx h1 hint (rot D).2 hDv', ?_⟩
    have hno : D.1 ∉ (stage ξ a₀ k₀).outerCycle := IntV.not_outer hint hDv
    obtain ⟨jj, -, hjj⟩ := faceT_isSome_of_nonouter ξ a₀ k₀ D.2 hno
    refine ⟨a₀ + (jj : ℤ), ?_, ?_⟩
    · rw [(stageDart_faces hint D.2 hDv).1]; exact hjj
    · rw [(stageDart_faces hint (rot D).2 hDv').2]
      exact (stageDart_corner hint D.2 hDv).symm.trans hjj
  · intro d d' hd hd'
    obtain ⟨D, hDv, rfl⟩ := plane_dart_exists h1 hjk hint hd
    obtain ⟨D', hDv', rfl⟩ := plane_dart_exists h1 hjk hint hd'
    have hsc : rot.SameCycle D D' := (Good.vt_eq_iff hs).mp (hDv.trans hDv'.symm)
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    have := (rtg_of_pow rot (fun D : Fin (2 * (stage ξ a₀ k₀).E.length) =>
      stageDart ξ a₀ k₀ D.1) (fun d d' => ∃ D : Fin (2 * (stage ξ a₀ k₀).E.length),
        (stage ξ a₀ k₀).vt D.1 = endId (shiftSeq ξ a₀) (j - a₀).toNat σ ∧
          d = stageDart ξ a₀ k₀ D.1 ∧ d' = stageDart ξ a₀ k₀ (rot D).1)
      (fun D => (stage ξ a₀ k₀).vt D.1 = endId (shiftSeq ξ a₀) (j - a₀).toNat σ)
      (fun D hD => (hrv D).trans hD) (fun D hD => ⟨D, hD, rfl, rfl⟩) hDv n).1
    rwa [hn] at this
  · rintro d d' ⟨D, hDv, rfl, rfl⟩ hb hb'
    have hDv' : (stage ξ a₀ k₀).vt (rot D).1 = endId (shiftSeq ξ a₀) (j - a₀).toNat σ :=
      (hrv D).trans hDv
    obtain ⟨i, hik, hli, hsd, hDe⟩ := stageDart_spec hint D.2 hDv
    obtain ⟨i', hik', hli', hsd', hDe'⟩ := stageDart_spec hint (rot D).2 hDv'
    rw [hsd] at hb
    rw [hsd'] at hb' ⊢
    simp only [decide_eq_true_eq] at hb
    simp only [decide_eq_false_iff_not] at hb'
    have hDodd : D.1 % 2 = 1 := hb
    have hRev : (rot D).1 % 2 = 0 := by omega
    obtain ⟨t, ht⟩ := rightOutPlane_isSome hO hV j σ
    have ht' := ht
    rw [rightOutPlane_eq_of_interior ξ j σ h1 hjk hint] at ht'
    unfold selTime at ht'
    obtain ⟨e, he, -⟩ := Option.bind_eq_some_iff.mp ht'
    have hs' : Good (stage ξ a₀ k₀) := hs
    have hDv2 : (stage ξ a₀ k₀).vt D.1 = endId (shiftSeq ξ a₀) (j - a₀).toNat σ := hDv
    have hv : IntV (stage ξ a₀ k₀) ((stage ξ a₀ k₀).vt D.1) := by rw [hDv2]; exact hint
    obtain ⟨d0, hd0, hde0⟩ := (rightOut_iff_isSel hs' D (d0 := D) hv e).mp (by rw [hDv2]; exact he)
    have hpf : ∀ d' : Fin (2 * (stage ξ a₀ k₀).E.length), (stage ξ a₀ k₀).vt d'.1 = (stage ξ a₀ k₀).vt D.1 →
        ((stage ξ a₀ k₀).presentFwd d'.1 = true ↔ d'.1 % 2 = 0) := by
      intro d' hd'
      rw [presentFwd_iff d'.2]
      exact ⟨fun h => h.1, fun h => ⟨h, IntV.present hs' hv hd' d'.2⟩⟩
    have hrotv : (stage ξ a₀ k₀).vt (rot D).1 = (stage ξ a₀ k₀).vt D.1 := hrv D
    have htail : (kRF (stage ξ a₀ k₀) hs' D).tail (rot D) = true := by
      rw [← presentFwd_eq_tail hs' D]
      exact (hpf (rot D) hrotv).mpr hRev
    have hnt : (kRF (stage ξ a₀ k₀) hs' D).tail D = false := by
      rw [← presentFwd_eq_tail hs' D]
      have : ¬ ((stage ξ a₀ k₀).presentFwd D.1 = true) := fun h => by have := (hpf D rfl).mp h; omega
      simpa using this
    have hsel : RFMapOn.isRightOut (kRF (stage ξ a₀ k₀) hs' D) (rot D) = true := by
      simp only [RFMapOn.isRightOut, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      refine ⟨htail, Or.inr ?_⟩
      have : (kRF (stage ξ a₀ k₀) hs' D).rot⁻¹ ((kRF (stage ξ a₀ k₀) hs' D).rot D) = D := by simp
      have e2 : ((kRF (stage ξ a₀ k₀) hs' D).rot)⁻¹ (rot D) = D := by
        change (kRF (stage ξ a₀ k₀) hs' D).rot⁻¹ ((kRF (stage ξ a₀ k₀) hs' D).rot D) = D
        exact this
      rw [e2]
      exact hnt
    have hsc : (kRF (stage ξ a₀ k₀) hs' D).rot.SameCycle D (rot D) := ⟨1, by simp [hrot]; rfl⟩
    have hdd : rot D = d0 := (hd0.2.2 (rot D) hsc hsel).symm ▸ rfl
    have hee : e = (rot D).1 / 2 := by rw [← hde0, ← hdd]
    have hrt : rightOutPlane ξ j σ = _ := rightOutPlane_eq_of_interior ξ j σ h1 hjk hint
    rw [hrt]
    unfold selTime
    rw [he, hee, Option.bind_some, ← hli', edgeTime_lamId (shiftSeq ξ a₀) hik']
    rfl
  · rintro d d' d'' ⟨D, hDv, rfl, rfl⟩ ⟨D', hDv', hDD, rfl⟩
    obtain ⟨i, hik, hli, hsd, hDe⟩ := stageDart_spec hint D.2 hDv
    obtain ⟨i', hik', hli', hsd', hDe'⟩ := stageDart_spec hint D'.2 hDv'
    rw [hsd, hsd'] at hDD
    have hi : i = i' := by have := congrArg Prod.fst hDD; simp only at this; omega
    have hb : decide (D.1 % 2 = 1) = decide (D'.1 % 2 = 1) := congrArg Prod.snd hDD
    have hD : D = D' := by
      apply Fin.ext
      rw [hDe, hDe', hi, hb]
    rw [hD]


/-- Among the outgoing darts at a vertex, the mirror time map reverses the time order: the
counterclockwise successor of an outgoing dart `λ_t` among the outgoing darts is created later
(`faceLeftOf_gt`, `faceRightOf_le`), and the mirror exchanges the two faces of an edge. -/
theorem tm_lt_of_out {ξ η : ℤ → Step} (hO : OscZ ξ) (hV : VertexExh ξ) (I : MirrorPlaneIso ξ η)
    (F : MirrorFaceMap I) {t t' : ℤ}
    (hv : (Quot.mk (Glue ξ) (t', false) : Vtx ξ) = Quot.mk (Glue ξ) (t, false)) (hlt : t < t') :
    I.tm t' < I.tm t := by
  obtain ⟨N, hN1, hN2, hN4, hN5⟩ := ring_exists_RF hO hV t false
  obtain ⟨c, hc⟩ := rightOutPlane_isSome hO hV t false
  have hcv : (Quot.mk (Glue ξ) (c, false) : Vtx ξ) = Quot.mk (Glue ξ) (t, false) :=
    rightOutPlane_vtx hc
  set Noo : ℤ × Bool → ℤ × Bool → Prop := fun a b => N a b ∧ a.2 = false ∧ b.2 = false with hNoo
  have hmono : ∀ a b, Noo a b → a.1 < b.1 ∧ I.tm b.1 < I.tm a.1 := by
    rintro ⟨ta, ba⟩ ⟨tb, bb⟩ ⟨hab, ha, hb⟩
    simp only at ha hb
    subst ha hb
    obtain ⟨-, -, f, hf1, hf2⟩ := hN1 _ _ hab
    have h1 : faceLeftOf ξ ta = some f := hf1
    have h2 : faceRightOf ξ tb = some f := hf2
    have h3 := (faceLeftOf_gt h1).1
    have h4 := (faceRightOf_le h2).1
    have h5 := (faceRightOf_le (F.faceLeft ta f h1)).1
    have h6 := (faceLeftOf_gt (F.faceRight tb f h2)).1
    refine ⟨?_, ?_⟩
    · show ta < tb
      omega
    · show I.tm tb < I.tm ta
      omega
  have hreach : ∀ d : ℤ × Bool, ReflTransGen N (c, false) d → d.2 = false →
      ReflTransGen Noo (c, false) d := by
    intro d hd
    induction hd with
    | refl => intro _; exact ReflTransGen.refl
    | @tail b x _ hbx ih =>
      intro hx
      cases hb : b.2 with
      | false => exact (ih hb).tail ⟨hbx, hb, hx⟩
      | true =>
        have h := hN4 b x hbx hb hx
        rw [hc] at h
        have hx1 : x.1 = c := (Option.some.inj h).symm
        have : x = (c, false) := Prod.ext hx1 hx
        rw [this]
  have huniq : Relator.RightUnique Noo := fun a b b' h h' => hN5 a b b' h.1 h'.1
  have hchain : ∀ a b, ReflTransGen Noo a b → a = b ∨ (a.1 < b.1 ∧ I.tm b.1 < I.tm a.1) := by
    intro a b hab
    induction hab with
    | refl => exact Or.inl rfl
    | @tail b x _ hbx ih =>
      have := hmono b x hbx
      rcases ih with rfl | ih
      · exact Or.inr this
      · exact Or.inr ⟨by omega, by omega⟩
  have r1 := hreach (t, false) (hN2 _ _ hcv rfl) rfl
  have r2 := hreach (t', false) (hN2 _ _ hcv hv) rfl
  rcases ReflTransGen.total_of_right_unique huniq r1 r2 with h | h
  · rcases hchain _ _ h with h | h
    · have := congrArg Prod.fst h; simp only at this; omega
    · exact h.2
  · rcases hchain _ _ h with h | h
    · have := congrArg Prod.fst h; simp only at this; omega
    · have := h.1; simp only at this; omega

end BipolarUniversality.Lemma53
