/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.EntryStage
public import BipolarUniversality.Internal.FuncEq.EntryDecomp
public import BipolarUniversality.Internal.FuncEq.Locality

/-!
# Entry decomposition in the half-plane quiver `M_{0,∞}` (packet P3, part 3)

Carriers.  `HalfPlane ζ` is the quiver of `M_{0,∞}` built from the one-sided step sequence `ζ`
(`ζ = shiftSeq ξ 0`).  `PastHP ζ n = SubQ (HalfPlane ζ) (PastArrow ζ n)` is its sub-quiver of the arrows
`λ_j`, `j ≤ n` (the past map `M_{0,τ-1}`, `τ = n + 1`; same vertex ids).  Entry vertices are
`entryVtx ζ n = urV m_n` (the old upper-right path `u_0 = y_J, …, u_ℓ`).

* `path_split`: every path of `HalfPlane ζ` from `x_0` is either a past path (ending at a vertex that is
  `x_0` or the head of a past edge) or splits as a past path to some `c ∈ urV m_n` followed by a path.
* `half_dist_eq_entryOpt`: for every vertex `w` that is an endpoint of a future edge `λ_b`, `b ≥ τ`,
  `XDP(x_0, w) = opt_{c ∈ urV m_n} [ XDP_{PastHP}(x_0, c) + XDP(c, w) ]`.
* `futureOnly_of_urV`: from `c ∈ urV m_n` every arrow of a path of `HalfPlane ζ` has time `≥ τ`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver

/-- The arrows of the past map: `λ_j` with `j ≤ n`. -/
def PastArrow (ζ : ℕ → Step) (n : ℕ) : ∀ a b : HalfPlane ζ, (a ⟶ b) → Prop :=
  fun _ _ e => ∃ j ≤ n, e.1 = lamId ζ j

/-- The sub-quiver of `HalfPlane ζ` of the past arrows `λ_j`, `j ≤ n`. -/
abbrev PastHP (ζ : ℕ → Step) (n : ℕ) : Type := SubQ (HalfPlane ζ) (PastArrow ζ n)

/-- The entry vertices: the old upper-right path `urV m_n = [u_0, …, u_ℓ]` of the stage `m_n`. -/
def entryVtx (ζ : ℕ → Step) (n : ℕ) : List ℕ := KState.urV (stageN ζ n)

section Split

variable {ζ : ℕ → Step} {k i j n : ℕ}
  (hk : 1 ≤ k) (hki : k ≤ i) (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1)
  (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k) (hz : ζ n = Step.face i j)

theorem zero_lt_nv (ζ : ℕ → Step) (n : ℕ) : 0 < (stageN ζ n).nv := by
  have := (inv_stageN ζ n).nv2
  omega

include hk hki hpos hLn hz in
theorem path_split {x : HalfPlane ζ} (r : Quiver.Path (hpOf ζ 0) x) :
    (∃ p : Quiver.Path (V := PastHP ζ n) (hpOf ζ 0) x, p.length = r.length ∧
      (x = hpOf ζ 0 ∨ ∃ a ≤ n, endId ζ a true = x)) ∨
    (∃ c ∈ entryVtx ζ n, ∃ (p : Quiver.Path (V := PastHP ζ n) (hpOf ζ 0) c) (q : Quiver.Path (V := HalfPlane ζ) c x),
      r.length = p.length + q.length) := by
  induction r with
  | nil => exact Or.inl ⟨.nil, rfl, Or.inl rfl⟩
  | @cons c d r e ih =>
    obtain ⟨m, hm1, hm2, hm3⟩ := arrow_data e
    rcases ih with ⟨p, hp, hx⟩ | ⟨c', hc', p, q, hl⟩
    · by_cases hmn : m ≤ n
      · left
        refine ⟨p.cons ⟨e, ⟨m, hmn, hm1⟩⟩, ?_, Or.inr ⟨m, hmn, hm3⟩⟩
        simp [Quiver.Path.length, hp]
      · right
        have hlt : @LT.lt ℕ _ c (stageN ζ n).nv := by
          rcases hx with rfl | ⟨a, ha, rfl⟩
          · exact zero_lt_nv ζ n
          · exact endId_lt_nv_of_le ha true
        have hc : c ∈ entryVtx ζ n := entry_vertex hk hki hpos hLn hz (b := m) (σ := false)
          (by omega) hm2 hlt
        refine ⟨c, hc, p, Path.nil.cons e, ?_⟩
        simp [Quiver.Path.length, hp]
    · right
      refine ⟨c', hc', p, q.cons e, ?_⟩
      simp only [Quiver.Path.length, hl]; omega

include hk hki hpos hLn hz in
/-- **Entry decomposition of `XDP` in `M_{0,∞}` (half-plane form).**  For every vertex id `w` that is an
endpoint of a future edge `λ_b`, `b ≥ τ = n + 1`:
`XDP(x_0, w) = opt_{c ∈ urV m_n} [ XDP_{M_{0,τ-1}}(x_0, c) + XDP_{M_{0,∞}}(c, w) ]`,
with `opt = max` (LDP) and `min` (SDP), `x_0 = hpOf ζ 0`. -/
theorem half_dist_eq_entryOpt (X : XDPKind) {w : HalfPlane ζ}
    (hw : ∃ (b : ℕ) (σ : Bool), n + 1 ≤ b ∧ endId ζ b σ = w) :
    XDPKind.dist (V := HalfPlane ζ) X (hpOf ζ 0) w =
      entryOpt X ((entryVtx ζ n).toFinset : Finset (HalfPlane ζ)) (fun c : HalfPlane ζ =>
        XDPKind.dist (V := PastHP ζ n) X (hpOf ζ 0) c + XDPKind.dist (V := HalfPlane ζ) X c w) := by
  refine dist_eq_entryOpt (P := PastArrow ζ n) X _ fun r => ?_
  rcases path_split hk hki hpos hLn hz r with ⟨p, hp, hx⟩ | ⟨c, hc, p, q, hl⟩
  · obtain ⟨b, σ, hb, hbw⟩ := hw
    have hlt : @LT.lt ℕ _ w (stageN ζ n).nv := by
      rcases hx with rfl | ⟨a, ha, rfl⟩
      · exact zero_lt_nv ζ n
      · exact endId_lt_nv_of_le ha true
    have hc : w ∈ entryVtx ζ n := entry_vertex hk hki hpos hLn hz hb hbw hlt
    exact ⟨w, (List.mem_toFinset (α := ℕ)).mpr hc, p, Path.nil, by simp [Quiver.Path.length, hp]⟩
  · exact ⟨c, (List.mem_toFinset (α := ℕ)).mpr hc, p, q, hl⟩

/-- An arrow of `HalfPlane ζ` leaving a vertex of `urV m_n`, or a vertex with id `≥ nv m_n`, is a
future arrow `λ_m` with `m ≥ n + 1`. -/
theorem arrow_future_of_inv {x y : HalfPlane ζ} (e : x ⟶ y)
    (hx : x ∈ entryVtx ζ n ∨ (stageN ζ n).nv ≤ x) :
    ∃ m : ℕ, e.1 = lamId ζ m ∧ n + 1 ≤ m ∧ endId ζ m false = x ∧ endId ζ m true = y := by
  obtain ⟨m, hm1, hm2, hm3⟩ := arrow_data e
  refine ⟨m, hm1, ?_, hm2, hm3⟩
  by_contra hmn
  have hmn' : m ≤ n := by omega
  rcases hx with hx | hx
  · exact endId_false_ne_of_urV hmn' hx hm2
  · have := endId_lt_nv_of_le (ζ := ζ) hmn' false
    omega

include hk hki hpos hLn hz in
/-- Vertices reachable from a vertex `c ∈ urV m_n` are in `urV m_n` or new (id `≥ nv m_n`). -/
theorem reach_inv {c x : HalfPlane ζ} (hc : c ∈ entryVtx ζ n) (p : Quiver.Path c x) :
    x ∈ entryVtx ζ n ∨ (stageN ζ n).nv ≤ x := by
  induction p with
  | nil => exact Or.inl hc
  | @cons a b p e ih =>
    obtain ⟨m, -, hm, hm2, hm3⟩ := arrow_future_of_inv e ih
    by_cases hlt : @LT.lt ℕ _ b (stageN ζ n).nv
    · exact Or.inl (entry_vertex hk hki hpos hLn hz hm hm3 hlt)
    · exact Or.inr (by omega)

include hk hki hpos hLn hz in
/-- **Locality at the entry vertices (half-plane form).**  From `c ∈ urV m_n`, every arrow leaving a
vertex reachable from `c` is a future arrow `λ_m`, `m ≥ τ = n + 1`. -/
theorem futureOnly_of_urV {c x y : HalfPlane ζ} (hc : c ∈ entryVtx ζ n) (p : Quiver.Path c x)
    (e : x ⟶ y) : ∃ m : ℕ, e.1 = lamId ζ m ∧ n + 1 ≤ m := by
  obtain ⟨m, h1, h2, -⟩ := arrow_future_of_inv e (reach_inv hk hki hpos hLn hz hc p)
  exact ⟨m, h1, h2⟩

end Split

end BipolarUniversality.FuncEq
end
