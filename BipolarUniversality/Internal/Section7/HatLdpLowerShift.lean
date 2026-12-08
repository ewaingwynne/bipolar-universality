module

public import Mathlib
public import BipolarUniversality.Internal.Section7.CellEmbed
public import BipolarBusemann.Internal.Section4.HalfPlaneVertex

/-!
# Section 7: the restarted cell embeds into the plain cell (Lemma 7.6, step 4, plane glue)

If `ζ' (δ + n) = ζ n` for all `n` (the sequence `ζ` is `ζ'` restarted at time `δ`), then the cell `M_{0,n}(ζ)`
maps by a quiver homomorphism into the cell `M_{0,δ+n}(ζ')`, sending the ends of the edge `λ_t` to the ends of
`λ_{δ+t}` (`shift_cell_prefunctor`).  Hence directed paths of the restarted cell are directed paths of the
plain cell of the same length (`shift_cell_ldp_le`).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open Quiver BipolarBusemann BipolarBusemann.KState

/-- **Restart embedding.** -/
theorem shift_cell_prefunctor (ζ ζ' : ℕ → Step) (δ : ℕ) (hζ : ∀ n, ζ' (δ + n) = ζ n) (n : ℕ) :
    ∃ F : StageVtx (stageN ζ n) ⥤q StageVtx (stageN ζ' (δ + n)),
      ∀ (t : ℕ) (σ : Bool) (v : StageVtx (stageN ζ n)), t ≤ n → v.1 = endId ζ t σ →
        (F.obj v).1 = endId ζ' (δ + t) σ := by
  obtain ⟨π, ψ, hV, hlam⟩ := EmbV.run δ hζ n
  have hwf := (good_stageN ζ n).inv.wf
  refine ⟨⟨fun v => ⟨ψ v.1, hV.ltv v.1 v.2⟩, fun {x y} e => ?_⟩, ?_⟩
  · obtain ⟨he, hm, ht, hh⟩ := e.2
    exact ⟨π e.1, hV.emb.lt e.1 he, hV.emb.pres e.1 he hm,
      by rw [hV.emb.tail e.1 he, ht], by rw [hV.emb.head e.1 he, hh]⟩
  · intro t σ v ht hv
    have hlt : lamId ζ t < (stageN ζ n).E.length :=
      lt_of_lt_of_le (lamId_lt ζ t) (stageN_E_mono ζ ht)
    show ψ v.1 = _
    rw [hv, endId_eq_edge_ends ζ' (show δ + t ≤ δ + n by omega) σ,
      endId_eq_edge_ends ζ ht σ, ← hlam t ht]
    cases σ
    · simp only [Bool.false_eq_true, ite_false]
      exact (hV.emb.tail _ hlt).symm
    · simp only [ite_true]
      exact (hV.emb.head _ hlt).symm

/-- Directed path lengths of the restarted cell are bounded by those of the plain cell between the images. -/
theorem shift_cell_ldp_le (ζ ζ' : ℕ → Step) (δ : ℕ) (hζ : ∀ n, ζ' (δ + n) = ζ n) (n : ℕ)
    (a b : StageVtx (stageN ζ n)) {t₁ t₂ : ℕ} {σ₁ σ₂ : Bool} (h₁ : t₁ ≤ n) (h₂ : t₂ ≤ n)
    (ha : a.1 = endId ζ t₁ σ₁) (hb : b.1 = endId ζ t₂ σ₂) :
    ∃ a' b' : StageVtx (stageN ζ' (δ + n)), a'.1 = endId ζ' (δ + t₁) σ₁ ∧ b'.1 = endId ζ' (δ + t₂) σ₂ ∧
      XDPKind.dist XDPKind.ldp a b ≤ XDPKind.dist XDPKind.ldp a' b' := by
  obtain ⟨F, hF⟩ := shift_cell_prefunctor ζ ζ' δ hζ n
  exact ⟨F.obj a, F.obj b, hF t₁ σ₁ a h₁ ha, hF t₂ σ₂ b h₂ hb, distLdp_le_of_prefunctor F a b⟩

end BipolarUniversality.Section7

end
