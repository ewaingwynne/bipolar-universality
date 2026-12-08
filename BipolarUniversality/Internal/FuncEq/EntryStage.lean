/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.StageTau
public import BipolarBusemann.Internal.Section4.Lemma43Vertex
public import BipolarBusemann.Internal.Section4.Lemma413Stack
public import BipolarBusemann.Internal.Quadrant.Persist

/-!
# Entry vertices of the future region: stage-level facts (packet P3, part 1)

Everything here is about the one-sided KMSW stages `m_t = stageN ζ t` of `M_{0,∞}`, hence about vertex
ids of `HalfPlane ζ`, and uses only the list-level invariants `KState.Inv` (no plane geometry).
Let `n = τ - 1` be the index of the data of `E^k_{ij}` (`hk hki hpos hLn hz` as in `StageTau.lean`).

* `inV_back_stage`: a vertex of stage `m` that is the tail of an upper-left edge or in `urV` of a later
  stage was already of this kind at stage `m`.
* `entry_vertex`: a vertex id of `m_{τ-1}` (id `< nv m_{τ-1}`) that is an endpoint of an edge `λ_b` with
  `b ≥ τ` lies in `urV m_{τ-1}` (the old upper-right path `u_0 = y_J, u_1, …, u_ℓ`; `ℓ = |UR(m_{τ-1})|`
  is finite).
* `not_past_out_of_urV`: no past edge `λ_a`, `a ≤ n`, starts at a vertex of `urV m_n`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant

section Back

theorem inV_back_step {s : KState} (h : KState.Inv s) (t : Step) {v : ℕ}
    (hv : InV (s.step t) v) (hlt : v < s.nv) : InV s v := by
  cases t with
  | east =>
    rcases inV_stepEast h (show InV s.stepEast v from hv) with h1 | h1
    · exact h1
    · omega
  | face x y =>
    rcases inV_stepFace h x y (show InV (s.stepFace x y) v from hv) with h1 | h1 | h1
    · exact h1
    · omega
    · omega

/-- Vertices that are in the frontier at a later stage were in the frontier at stage `m`. -/
theorem inV_back_stage (ζ : ℕ → Step) {m b : ℕ} (hmb : m ≤ b) {v : ℕ}
    (hv : InV (stageN ζ b) v) (hlt : v < (stageN ζ m).nv) : InV (stageN ζ m) v := by
  induction b, hmb using Nat.le_induction with
  | base => exact hv
  | succ b hb ih =>
    refine ih ?_
    refine inV_back_step (inv_stageN ζ b) (ζ b) ?_ ?_
    · exact hv
    · exact lt_of_lt_of_le hlt (nv_stageN_mono ζ hb)

theorem inV_endId (ζ : ℕ → Step) (b : ℕ) (σ : Bool) : InV (stageN ζ b) (endId ζ b σ) := by
  cases σ
  · exact inV_active (inv_stageN ζ b)
  · right
    simp [endId, KState.urV]

theorem endId_lt_nv' (ζ : ℕ → Step) (b : ℕ) (σ : Bool) : endId ζ b σ < (stageN ζ b).nv :=
  inV_lt (inv_stageN ζ b) (inV_endId ζ b σ)

end Back

section Entry

variable {ζ : ℕ → Step} {k i j n : ℕ}

/-- The part of `urV m_τ` below `nv m_{τ-1}` is contained in `urV m_{τ-1}` (the face step at `τ`
consumes all of `UL` and only adds new vertices on top of the old upper-right path). -/
theorem urV_succ_old (hz : ζ n = Step.face i j) {v : ℕ}
    (hv : v ∈ KState.urV (stageN ζ (n + 1))) (hlt : v < (stageN ζ n).nv) :
    v ∈ KState.urV (stageN ζ n) := by
  have hI := inv_stageN ζ n
  have hft : (KState.ft (stageN ζ n)) ∈ KState.urV (stageN ζ n) := by simp [KState.ft, KState.urV]
  have hlt' : ∀ f, f < (stageN ζ n).E.length → ((stageN ζ n).stepFace i j).edge f = (stageN ζ n).edge f :=
    fun f hf => KState.face_old _ i j hf
  rw [stageN_face hz] at hv
  simp only [KState.urV, List.mem_cons, List.mem_map] at hv
  rcases hv with hv | ⟨f, hf, rfl⟩
  · rw [KState.active_stepFace, KState.face_lam] at hv
    by_cases hy : 0 < j
    · simp [KState.faceLam, hy] at hv; omega
    · have : v = KState.ft (stageN ζ n) := by simpa [KState.faceLam, hy] using hv
      rw [this]; exact hft
  · rw [KState.stepFace_UR] at hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
      have ht' := List.mem_range.mp ht
      rw [KState.face_mR _ i j ht'] at hlt ⊢
      by_cases hc : t + 1 < j
      · simp [hc] at hlt; omega
      · simpa [hc] using hft
    · have hf' := hI.wf.lt f (by simp [hf])
      rw [hlt' f hf']
      simp only [KState.urV, List.mem_cons, List.mem_map]
      exact Or.inr ⟨f, hf, rfl⟩

/-- **Entry vertices (stage level).**  On the data of `E^k_{ij}` (`n = τ - 1`), a vertex id `v` of the
stage `m_{τ-1}` that is an endpoint of an edge `λ_b` with `b ≥ τ` lies in `urV m_{τ-1}`
(the old upper-right path). -/
theorem entry_vertex (hk : 1 ≤ k) (hki : k ≤ i) (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1)
    (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k) (hz : ζ n = Step.face i j) {v b : ℕ} {σ : Bool}
    (hb : n + 1 ≤ b) (hv : endId ζ b σ = v) (hlt : v < (stageN ζ n).nv) :
    v ∈ KState.urV (stageN ζ n) := by
  have h1 : InV (stageN ζ b) v := hv ▸ inV_endId ζ b σ
  have h2 : InV (stageN ζ (n + 1)) v :=
    inV_back_stage ζ hb h1 (lt_of_lt_of_le hlt (nv_stageN_mono ζ (Nat.le_succ n)))
  rcases h2 with ⟨e, he, rfl⟩ | hu
  · rw [(stage_succ_UL hk hki hpos hLn hz).1] at he
    have he' : e = lamId ζ (n + 1) := by simpa using he
    subst he'
    have h3 : endId ζ (n + 1) false = ((stageN ζ (n + 1)).edge (lamId ζ (n + 1))).tail :=
      endId_false _ _
    rw [← h3, endId_tau_false hk hki hpos hLn hz] at hlt
    omega
  · exact urV_succ_old hz hu hlt

/-- No past edge `λ_a` (`a ≤ n`) starts at a vertex of `urV m_n`. -/
theorem endId_false_ne_of_urV {a : ℕ} (ha : a ≤ n) {c : ℕ} (hc : c ∈ KState.urV (stageN ζ n)) :
    endId ζ a false ≠ c := by
  intro h
  have hI := inv_stageN ζ n
  obtain ⟨hlt, ht, -, hm⟩ := stageN_edge_old ζ ha (KState.lamId_lt ζ a)
  have hmiss : ((stageN ζ a).edge (lamId ζ a)).missing = false :=
    (inv_stageN ζ a).wf.ul _ (inv_stageN ζ a).wf.active_mem
  refine hI.snk_pres _ hlt (hm hmiss) ?_
  have h3 : endId ζ a false = ((stageN ζ a).edge (lamId ζ a)).tail := endId_false _ _
  rw [ht, ← h3, h]
  exact hc

/-- The tail of a past edge is not in `urV m_n`; the head of a past edge is below `nv m_n`. -/
theorem endId_lt_nv_of_le {a : ℕ} (ha : a ≤ n) (σ : Bool) : endId ζ a σ < (stageN ζ n).nv :=
  lt_of_lt_of_le (endId_lt_nv' ζ a σ) (nv_stageN_mono ζ ha)

end Entry

end BipolarUniversality.FuncEq
end
