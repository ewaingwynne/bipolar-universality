/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarBusemann.Internal.Section4.Lemma413Beta
public import BipolarBusemann.Internal.Section4.Lemma43Stopping
public import BipolarBusemann.Internal.Section4.ContainTau
public import BipolarBusemann.Internal.Section4.HalfPlaneEdge
public import BipolarBusemann.Internal.Section4.Lemma43EastMain
public import BipolarBusemann.Frozen.Infinite.yVtx
public import BipolarBusemann.Frozen.Infinite.zVtx
public import BipolarUniversality.Internal.FuncEq.Prop45
public import BipolarUniversality.Frozen.Defs.EEvent

/-!
# Stage-level structure at `τ` (packet P0 of the functional-equation route)

`τ = tauNeg ξ = westTime 1 (shiftSeq ξ 0)` is the first time `n ≥ 1` with `L(n) < 0`.  On
`E^k_{ij}` (`L ≥ 0` up to `n = τ - 1`, `L(n) = i - k`, step `n` equal to `face i j`; see
`exists_stage_of_mem_EEvent`) for the one-sided walk `ζ = shiftSeq ξ 0`:

* (a) `L(n) = |UL(m_n)| - 1 - |LL(m_n)|` (`ZwalkN_fst_eq_UL_sub_LL`);
* (b) the face added at step `τ` has type `(j + 1, i + 1)` and its source is `x_{-1} = tail(λ_τ)`;
* (c) `J = i + 1 - k = |UL(m_{τ-1})|`, `UL(m_{τ-1})` is an initial segment of `β^V` and `y_J` is the
  head of `λ_{τ-1}`;
* (d) `x'_0 = x_{-1}` and `x'_{j+1} = y_J` as plane vertices of `M_{-∞,∞}`, for the vertices
  `x'_m = xk (shiftSeq ξ τ) m` of `M_{τ,∞}` (`plane_xprime_zero_eq`, `plane_xprime_succ_eq`).
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant
  BipolarBusemann.Infrastructure.Walk

/-- (a) `L(n) = |UL(m_n)| - 1 - |LL(m_n)|` for the stage `m_n = stageN ζ n` (unconditional). -/
theorem ZwalkN_fst_eq_UL_sub_LL (ζ : ℕ → Step) (n : ℕ) :
    (ZwalkN ζ n).1 = ((stageN ζ n).UL.length : ℤ) - 1 - ((stageN ζ n).LL.length : ℤ) := by
  obtain ⟨h1, h2, -⟩ := lengths_stageN ζ n
  omega

section Stage

variable {ζ : ℕ → Step} {k i j n : ℕ}

/-- A face step `(-i, j)` at index `n` lowers `L` by `i`. -/
theorem ZwalkN_fst_succ_of_face (hz : ζ n = Step.face i j) :
    (ZwalkN ζ (n + 1)).1 = (ZwalkN ζ n).1 - i := by
  rw [ZwalkN_succ, hz]; simp [Step.vec]; ring

/-- While `L ≥ 0` up to time `n`: `LL(m_n) = []` and `|UL(m_n)| = L(n) + 1`. -/
theorem stage_LL_UL_before (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1) :
    (stageN ζ n).LL = [] ∧ ((stageN ζ n).UL.length : ℤ) = (ZwalkN ζ n).1 + 1 := by
  obtain ⟨h1, h2, -⟩ := lengths_stageN ζ n
  have hm : walkMin (fun j => (ZwalkN ζ j).1) n = 0 :=
    walkMin_eq_zero n (by simp [ZwalkN]) hpos
  rw [hm] at h1 h2
  exact ⟨List.length_eq_zero_iff.mp (by omega), by omega⟩

/-- On the data of `E^k_{ij}` (`L ≥ 0` up to `n`, `L(n) = i - k`, `ζ n = face i j`), the first ladder time is `τ = n + 1`. -/
theorem Tk_one_eq (hL : ∀ c : ℤ, ∃ m, (ZwalkN ζ m).1 ≤ c) (hk : 1 ≤ k)
    (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1) (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k)
    (hz : ζ n = Step.face i j) : Tk ζ 1 = n + 1 := by
  have hL1 : (ZwalkN ζ (n + 1)).1 = -(k : ℤ) := by rw [ZwalkN_fst_succ_of_face hz, hLn]; ring
  have hs := Tk_succ hL 0
  simp only [Nat.zero_add, Tk_zero] at hs
  obtain ⟨h1, h2, h3⟩ := hs
  have h0 : (ZwalkN ζ 0).1 = 0 := by simp [ZwalkN]
  have hT : (ZwalkN ζ (Tk ζ 1)).1 < 0 := by simpa [Lw1, h0] using h2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hpos (Tk ζ 1) (by omega)
    omega
  · have := h3 (n + 1) (by omega) (by omega)
    simp only [Lw1, h0] at this
    omega


/-- `J := i + 1 - k = |UL(m_{τ-1})|` (c). -/
theorem stage_UL_length_before (hki : k ≤ i) (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1)
    (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k) : (stageN ζ n).UL.length = i + 1 - k := by
  have := (stage_LL_UL_before hpos).2
  omega

/-- The face step `(-i, j)` at `m_{τ-1}` creates `k` new lower-left edges and consumes the whole `UL`. -/
theorem fm_before (hk : 1 ≤ k) (hki : k ≤ i) (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1)
    (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k) :
    KState.fm (stageN ζ n) i = k ∧ KState.fj (stageN ζ n) i = 0 := by
  have h := stage_UL_length_before hki hpos hLn
  unfold KState.fm KState.fj KState.faceM KState.faceJ
  rw [h]
  omega

/-- `LL(m_τ)` consists of the `k` new missing edges (ids `E.length + t`, `t < k`). -/
theorem stage_succ_LL (hk : 1 ≤ k) (hki : k ≤ i) (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1)
    (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k) (hz : ζ n = Step.face i j) :
    (stageN ζ (n + 1)).LL = (List.range k).map (fun t => (stageN ζ n).E.length + t) := by
  obtain ⟨hm, -⟩ := fm_before hk hki hpos hLn
  rw [stageN_face hz, KState.stepFace_LL, hm, (stage_LL_UL_before hpos).1, List.append_nil]

/-- `UL(m_τ) = [λ_τ]` and `λ_τ` has id `|E(m_{τ-1})| + k`. -/
theorem stage_succ_UL (hk : 1 ≤ k) (hki : k ≤ i) (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1)
    (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k) (hz : ζ n = Step.face i j) :
    (stageN ζ (n + 1)).UL = [lamId ζ (n + 1)] ∧
      lamId ζ (n + 1) = (stageN ζ n).E.length + k := by
  obtain ⟨hm, hj⟩ := fm_before hk hki hpos hLn
  have hUL : (stageN ζ (n + 1)).UL = [(stageN ζ n).E.length + k] := by
    rw [stageN_face hz, KState.stepFace_UL, hm, hj]; simp
  have hl : lamId ζ (n + 1) = (stageN ζ n).E.length + k := by
    unfold lamId KState.active; rw [hUL]; simp
  exact ⟨by rw [hUL, hl], hl⟩

/-- The face added at step `τ` has right boundary `LL(m_τ) ++ UL(m_{τ-1})` and left boundary `λ_τ` followed by `j` new missing edges. -/
theorem stage_succ_faces (hk : 1 ≤ k) (hki : k ≤ i) (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1)
    (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k) (hz : ζ n = Step.face i j) :
    (stageN ζ (n + 1)).faces = (stageN ζ n).faces ++
      [((stageN ζ (n + 1)).LL ++ (stageN ζ n).UL, lamId ζ (n + 1) ::
        (List.range j).map (fun t => (stageN ζ n).E.length + k + 1 + t))] := by
  obtain ⟨hm, hj⟩ := fm_before hk hki hpos hLn
  rw [stage_succ_LL hk hki hpos hLn hz, (stage_succ_UL hk hki hpos hLn hz).2, stageN_face hz,
    KState.stepFace_faces, hm, hj, List.drop_zero]

/-- (b) The face added at step `τ` has type `(j + 1, i + 1)`. -/
theorem stage_succ_faceTypes (hk : 1 ≤ k) (hki : k ≤ i) (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1)
    (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k) (hz : ζ n = Step.face i j) :
    (stageN ζ (n + 1)).faceTypes = (stageN ζ n).faceTypes ++ [(j + 1, i + 1)] := by
  unfold KState.faceTypes
  rw [stage_succ_faces hk hki hpos hLn hz, List.map_append, List.map_singleton]
  have h1 := stage_UL_length_before hki hpos hLn
  have h2 : (stageN ζ (n + 1)).LL.length = k := by
    rw [stage_succ_LL hk hki hpos hLn hz]; simp
  simp only [List.length_cons, List.length_map, List.length_range, List.length_append, h1, h2]
  rw [show k + (i + 1 - k) = i + 1 by omega]

/-- `tail(λ_τ)` is the first new vertex `nv(m_{τ-1})`. -/
theorem endId_tau_false (hk : 1 ≤ k) (hki : k ≤ i) (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1)
    (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k) (hz : ζ n = Step.face i j) :
    endId ζ (n + 1) false = (stageN ζ n).nv :=
  endId_face_new hz (by rw [(fm_before hk hki hpos hLn).1]; omega)

/-- (b) `x_{-1} = tail(λ_τ)` (`xWest` skips the interior vertices of the new lower-left chain). -/
theorem xWest_one_eq (hL : ∀ c : ℤ, ∃ m, (ZwalkN ζ m).1 ≤ c) (hk : 1 ≤ k)
    (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1)
    (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k) (hz : ζ n = Step.face i j) :
    xWest ζ 1 = some (endId ζ (n + 1) false) := by
  have hT := Tk_one_eq hL hk hpos hLn hz
  rw [xWest_eq hL, westVtx_Tk hL, hT]

/-- `x_{-1}` and `τ_{-1}` in terms of `xk` and `tauK`. -/
theorem xk_neg_one_eq (hL : ∀ c : ℤ, ∃ m, (ZwalkN ζ m).1 ≤ c) (hk : 1 ≤ k)
    (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1)
    (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k) (hz : ζ n = Step.face i j) :
    xk ζ (-1) = some (endId ζ (n + 1) false) ∧ tauK ζ (-1) = some (n + 1) := by
  have hT := Tk_one_eq hL hk hpos hLn hz
  have h1 := xk_neg hL 1
  have h2 := tauK_neg hL 1
  rw [hT] at h1 h2
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- `westTime 1 ζ = τ`. -/
theorem westTime_one_eq (hL : ∀ c : ℤ, ∃ m, (ZwalkN ζ m).1 ≤ c) (hk : 1 ≤ k)
    (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1)
    (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k) (hz : ζ n = Step.face i j) :
    westTime 1 ζ = ((n + 1 : ℕ) : ℕ∞) := by
  rw [westTime_eq hL, Tk_one_eq hL hk hpos hLn hz]

/-- `N^L_1 = τ`. -/
theorem NLk_zero_eq (hL : ∀ c : ℤ, ∃ m, (ZwalkN ζ m).1 ≤ c) (hk : 1 ≤ k)
    (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1)
    (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k) (hz : ζ n = Step.face i j) :
    NLk ζ 0 = n + 1 := by
  have h := Tk_one_eq hL hk hpos hLn hz
  rw [← h]
  simp [NLk, nlOf, NRk, Tk, ladderT]

/-- The first block of `β_0` is `UL(m_{τ-1})`. -/
theorem Zblk_zero_eq (hL : ∀ c : ℤ, ∃ m, (ZwalkN ζ m).1 ≤ c) (hk : 1 ≤ k)
    (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1)
    (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k) (hz : ζ n = Step.face i j) :
    Zblk ζ 0 = (stageN ζ n).UL := by
  unfold Zblk
  rw [NLk_zero_eq hL hk hpos hLn hz, NRk_zero]
  simp [stageN, KState.init]

/-- The first `|Z_0|` edges of `β_0` sit in block `0`. -/
theorem bst_zero_of_lt {ζ : ℕ → Step} : ∀ m, m < (Zblk ζ 0).length → bst ζ m = (0, m) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    simp only [bst, h]
    simp [hm]


/-- The leftmost-path vertices `leftVtxHalf ζ x_0 m` are the `β_0` vertices `bvtx`. -/
theorem leftVtxHalf_eq_bvtx (hL : ∀ c : ℤ, ∃ m, (ZwalkN ζ m).1 ≤ c)
    (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) (m : ℕ) :
    leftVtxHalf ζ (endId ζ 0 false) m = some (bvtx ζ m) := by
  induction m with
  | zero =>
    obtain ⟨z0, Z, A, Lb, -, hZ, ht, -, -⟩ := Zblk_spec hL 0
    have : bedge ζ 0 = z0 := by unfold bedge; simp only [bst]; rw [hZ]; rfl
    unfold bvtx
    rw [this]
    simp only [bst]
    rw [ht, NRk_zero]
    rfl
  | succ m ih =>
    simp only [leftVtxHalf, ih, Option.bind_some, bedge_leftOut hL, bedge_end hL hR]

section UL

variable (hL : ∀ c : ℤ, ∃ m, (ZwalkN ζ m).1 ≤ c) (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c)
  (hk : 1 ≤ k) (hki : k ≤ i) (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1)
  (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k) (hz : ζ n = Step.face i j)

include hL hR hk hki hpos hLn hz

/-- (c) `UL(m_{τ-1})` is an initial segment of the leftmost path `β^V` from `x_0`. -/
theorem leftPathHalf_eq_UL {m : ℕ} (hm : m < i + 1 - k) :
    leftPathHalf ζ m (endId ζ 0 false) = (stageN ζ n).UL[m]? := by
  have hlen : (Zblk ζ 0).length = i + 1 - k := by
    rw [Zblk_zero_eq hL hk hpos hLn hz, stage_UL_length_before hki hpos hLn]
  rw [leftPathHalf_bedge hL hR m]
  unfold bedge
  rw [bst_zero_of_lt m (by omega)]
  simp only
  rw [Zblk_zero_eq hL hk hpos hLn hz, List.getD_eq_getElem _ _ (by
    rw [stage_UL_length_before hki hpos hLn]; omega)]
  rw [List.getElem?_eq_getElem]

/-- (c) `y_m` is the tail of the `m`-th edge of `UL(m_{τ-1})`, `m < J`. -/
theorem yVtx_eq_UL_tail {m : ℕ} (hm : m < i + 1 - k) :
    ∃ e, (stageN ζ n).UL[m]? = some e ∧ yVtx ζ m = some ((stageN ζ n).edge e).tail := by
  have hlen : (Zblk ζ 0).length = i + 1 - k := by
    rw [Zblk_zero_eq hL hk hpos hLn hz, stage_UL_length_before hki hpos hLn]
  have hU : m < (stageN ζ n).UL.length := by
    rw [stage_UL_length_before hki hpos hLn]; exact hm
  refine ⟨(stageN ζ n).UL[m], List.getElem?_eq_getElem hU, ?_⟩
  unfold yVtx
  rw [leftVtxHalf_eq_bvtx hL hR]
  unfold bvtx bedge
  rw [bst_zero_of_lt m (by omega)]
  simp only
  rw [NLk_zero_eq hL hk hpos hLn hz, Zblk_zero_eq hL hk hpos hLn hz,
    List.getD_eq_getElem _ _ hU]
  rfl

/-- (c) `y_J` exists and equals the head of `λ_{τ-1}`. -/
theorem yVtx_J_eq : yVtx ζ (i + 1 - k) = some (endId ζ n true) := by
  have hlen : (Zblk ζ 0).length = i + 1 - k := by
    rw [Zblk_zero_eq hL hk hpos hLn hz, stage_UL_length_before hki hpos hLn]
  obtain ⟨J, hJ⟩ : ∃ J, i + 1 - k = J + 1 := ⟨i - k, by omega⟩
  have hU : J < (stageN ζ n).UL.length := by
    rw [stage_UL_length_before hki hpos hLn]; omega
  have hact0 : (stageN ζ n).active = (stageN ζ n).UL[J] := by
    unfold KState.active
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some]
    congr 1
    rw [stage_UL_length_before hki hpos hLn]; omega
  have hbe : bedge ζ J = (stageN ζ n).active := by
    unfold bedge
    rw [bst_zero_of_lt J (by omega)]
    simp only
    rw [Zblk_zero_eq hL hk hpos hLn hz, List.getD_eq_getElem _ _ hU, hact0]
  have hact : (stageN ζ n).active < (stageN ζ n).E.length :=
    (inv_stageN ζ n).wf.lt _ (by rw [hact0]; simp [List.getElem_mem hU])
  rw [hJ]
  show leftVtxHalf ζ (endId ζ 0 false) (J + 1) = _
  simp only [leftVtxHalf, leftVtxHalf_eq_bvtx hL hR, Option.bind_some, bedge_leftOut hL, hbe]
  rw [edgeEnd_of_lt ζ hact true, endId_true]
  simp


/-- (d) The last edge of the left boundary of the new face ends at `y_J`. -/
theorem edgeEnd_left_last_true :
    edgeEnd ζ ((stageN ζ n).E.length + k + j) true = yVtx ζ (i + 1 - k) := by
  rw [yVtx_J_eq hL hR hk hki hpos hLn hz]
  obtain ⟨hm, -⟩ := fm_before hk hki hpos hLn
  have hft : KState.ft (stageN ζ n) = endId ζ n true := by
    rw [endId_true]; rfl
  have hlen : (stageN ζ n).E.length + k + j < (stageN ζ (n + 1)).E.length := by
    rw [stageN_face hz, KState.face_len, hm]; omega
  rw [edgeEnd_of_lt ζ hlen true]
  rw [stageN_face hz]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have := KState.face_lam (stageN ζ n) i 0
    rw [hm] at this
    rw [Nat.add_zero, this]
    simp [KState.faceLam, hft]
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have := KState.face_mR (stageN ζ n) i (j' + 1) (i := j') (by omega)
    rw [hm] at this
    rw [show (stageN ζ n).E.length + k + (j' + 1) = (stageN ζ n).E.length + k + 1 + j' by omega,
      this]
    simp [hft]

end UL

section East

variable {ζ : ℕ → Step}

/-- The second coordinate of the shifted walk. -/
theorem Rw2_shiftN (ζ : ℕ → Step) (a t : ℕ) :
    Rw2 (shiftN a ζ) t = Rw2 ζ (a + t) - Rw2 ζ a := by
  have := congrArg Prod.snd (ZwalkN_add_shiftN ζ a t)
  simp only [Prod.snd_add] at this
  unfold Rw2
  omega

/-- `R` of a shifted walk is unbounded below if `R` is. -/
theorem hR_shiftN (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) (a : ℕ) :
    ∀ c : ℤ, ∃ t, Rw2 (shiftN a ζ) t ≤ c := by
  intro c
  set M : ℤ := (Finset.range (a + 1)).inf' ⟨0, by simp⟩ (Rw2 ζ) with hM
  obtain ⟨m, hm⟩ := hR (min (c + Rw2 ζ a) M - 1)
  have hma : a < m := by
    by_contra hle
    push Not at hle
    have h1 : M ≤ Rw2 ζ m := Finset.inf'_le _ (by simp; omega)
    have := min_le_right (c + Rw2 ζ a) M
    omega
  refine ⟨m - a, ?_⟩
  rw [Rw2_shiftN, show a + (m - a) = m by omega]
  have := min_le_left (c + Rw2 ζ a) M
  omega

variable (hL : ∀ c : ℤ, ∃ m, (ZwalkN ζ m).1 ≤ c) (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c)
  {k i j n : ℕ} (hk : 1 ≤ k) (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1)
  (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k) (hz : ζ n = Step.face i j)

include hL hR hk hpos hLn hz

/-- (d) `N^R_2 = τ + η'_{j+1}`, where `η'_m` is the first time `R' ≤ -m` of the walk shifted by `τ`. -/
theorem NRk_one_eq :
    NRk ζ 1 = (n + 1) + eta (shiftN (n + 1) ζ) (j + 1) := by
  have hNL := NLk_zero_eq hL hk hpos hLn hz
  obtain ⟨hlt, hv, hmin⟩ := NRk_spec hL hR 0
  simp only [Nat.zero_add] at hlt hv hmin
  simp only [hNL, Nat.add_sub_cancel] at hlt hv hmin
  have hR' := hR_shiftN hR (n + 1)
  obtain ⟨he1, he2⟩ := eta_spec hR' (j + 1)
  set e := eta (shiftN (n + 1) ζ) (j + 1) with he
  have hRn1 : Rw2 ζ (n + 1) = Rw2 ζ n + j := by
    rw [Rw2_succ, hz]; simp [Step.vec]
  have hR'0 : ∀ t, Rw2 (shiftN (n + 1) ζ) t = Rw2 ζ (n + 1 + t) - Rw2 ζ (n + 1) :=
    Rw2_shiftN ζ (n + 1)
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h0 | h
    · rw [h0] at he1
      have : Rw2 (shiftN (n + 1) ζ) 0 = 0 := by simp [Rw2, ZwalkN]
      omega
    · exact h
  apply le_antisymm
  · by_contra hcon
    push Not at hcon
    have hge : n + 1 + 1 ≤ n + 1 + e := by omega
    have hne := hmin (n + 1 + e) (by omega) hcon
    have h1 := hR'0 e
    have h2 := he2 (e - 1) (by omega)
    rw [hR'0] at h2
    have h3 := Rw2_step_ge ζ (n + 1 + (e - 1))
    rw [show n + 1 + (e - 1) + 1 = n + 1 + e by omega] at h3
    omega
  · by_contra hcon
    push Not at hcon
    have h1 := he2 (NRk ζ 1 - (n + 1)) (by omega)
    rw [hR'0, show n + 1 + (NRk ζ 1 - (n + 1)) = NRk ζ 1 by omega] at h1
    omega

/-- (d) `λ^-_{τ + η'_{j+1}} = λ^+_{τ-1}` (as vertex ids of `M_{0,∞}`). -/
theorem endId_east_eq :
    endId ζ ((n + 1) + eta (shiftN (n + 1) ζ) (j + 1)) false = endId ζ n true := by
  rw [← NRk_one_eq hL hR hk hpos hLn hz]
  have := P4_vertex hL hR 0
  rwa [NLk_zero_eq hL hk hpos hLn hz, show n + 1 - 1 = n by omega] at this

end East

section Plane

variable (ξ : ℤ → Step) {k i j n : ℕ}

/-- (d) `x'_0 = x_{-1}` as plane vertices (`ξ` two-sided). -/
theorem plane_xprime_zero_eq (hL : ∀ c : ℤ, ∃ m, (ZwalkN (shiftSeq ξ 0) m).1 ≤ c) (hk : 1 ≤ k)
    (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN (shiftSeq ξ 0) m).1)
    (hLn : (ZwalkN (shiftSeq ξ 0) n).1 = (i : ℤ) - k) (hz : shiftSeq ξ 0 n = Step.face i j) :
    ∃ a b : ℕ, xk (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) 0 = some a ∧ xk (shiftSeq ξ 0) (-1) = some b ∧
      (planeVtxOf ξ ((n + 1 : ℕ) : ℤ) a : Vtx ξ) = (planeVtxOf ξ 0 b : Vtx ξ) := by
  refine ⟨endId (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) 0 false, endId (shiftSeq ξ 0) (n + 1) false,
    xk_zero _, (xk_neg_one_eq hL hk hpos hLn hz).1, ?_⟩
  rw [planeVtxOf_endId, planeVtxOf_endId]
  congr 2
  push_cast; ring

/-- (d) `x'_{j+1} = y_J` as plane vertices. -/
theorem plane_xprime_succ_eq (hL : ∀ c : ℤ, ∃ m, (ZwalkN (shiftSeq ξ 0) m).1 ≤ c)
    (hR : ∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ 0) m ≤ c) (hk : 1 ≤ k) (hki : k ≤ i)
    (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN (shiftSeq ξ 0) m).1)
    (hLn : (ZwalkN (shiftSeq ξ 0) n).1 = (i : ℤ) - k) (hz : shiftSeq ξ 0 n = Step.face i j) :
    ∃ a b : ℕ, xk (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) ((j + 1 : ℕ) : ℤ) = some a ∧
      yVtx (shiftSeq ξ 0) (i + 1 - k) = some b ∧
      (planeVtxOf ξ ((n + 1 : ℕ) : ℤ) a : Vtx ξ) = (planeVtxOf ξ 0 b : Vtx ξ) := by
  have hR' := hR_shiftN hR (n + 1)
  have heta : eta (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) (j + 1) = eta (shiftN (n + 1) (shiftSeq ξ 0)) (j + 1) := by
    rw [shiftSeq_natCast]
  refine ⟨endId (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) (eta (shiftSeq ξ ((n + 1 : ℕ) : ℤ)) (j + 1)) false,
    endId (shiftSeq ξ 0) n true, ?_, yVtx_J_eq hL hR hk hki hpos hLn hz, ?_⟩
  · rw [shiftSeq_natCast]
    exact xk_pos hR' (by omega)
  · rw [planeVtxOf_endId, planeVtxOf_endId, heta]
    have h := endId_east_eq hL hR hk hpos hLn hz
    have h2 := (quot_eq_iff_endId ξ 0 ((n + 1) + eta (shiftN (n + 1) (shiftSeq ξ 0)) (j + 1)) n false true).2 h
    rw [← h2]
    congr 2
    push_cast; ring

end Plane

/-- `|LL(m_τ)| = k`. -/
theorem stage_succ_LL_length (hk : 1 ≤ k) (hki : k ≤ i) (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1)
    (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k) (hz : ζ n = Step.face i j) :
    (stageN ζ (n + 1)).LL.length = k := by
  rw [stage_succ_LL hk hki hpos hLn hz]; simp

/-- `L(τ) = -k`. -/
theorem ZwalkN_fst_tau (hz : ζ n = Step.face i j) (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k) :
    (ZwalkN ζ (n + 1)).1 = -(k : ℤ) := by
  rw [ZwalkN_fst_succ_of_face hz, hLn]; ring

/-- Summary of (a)-(d), deterministic form. -/
theorem stageTau_summary (hL : ∀ c : ℤ, ∃ m, (ZwalkN ζ m).1 ≤ c)
    (hR : ∀ c : ℤ, ∃ m, Rw2 ζ m ≤ c) (hk : 1 ≤ k) (hki : k ≤ i)
    (hpos : ∀ m ≤ n, 0 ≤ (ZwalkN ζ m).1) (hLn : (ZwalkN ζ n).1 = (i : ℤ) - k)
    (hz : ζ n = Step.face i j) :
    westTime 1 ζ = ((n + 1 : ℕ) : ℕ∞) ∧ tauK ζ (-1) = some (n + 1) ∧
    (ZwalkN ζ (n + 1)).1 = -(k : ℤ) ∧
    (stageN ζ n).LL = [] ∧ (stageN ζ n).UL.length = i + 1 - k ∧
    (stageN ζ (n + 1)).LL.length = k ∧ (stageN ζ (n + 1)).UL = [lamId ζ (n + 1)] ∧
    (stageN ζ (n + 1)).faceTypes = (stageN ζ n).faceTypes ++ [(j + 1, i + 1)] ∧
    xk ζ (-1) = some (endId ζ (n + 1) false) ∧ xWest ζ 1 = some (endId ζ (n + 1) false) ∧
    endId ζ (n + 1) false = ((stageN ζ (n + 1)).edge (lamId ζ (n + 1))).tail ∧
    yVtx ζ (i + 1 - k) = some (endId ζ n true) ∧
    edgeEnd ζ ((stageN ζ n).E.length + k + j) true = yVtx ζ (i + 1 - k) ∧
    (∀ m, m < i + 1 - k → leftPathHalf ζ m (endId ζ 0 false) = (stageN ζ n).UL[m]?) :=
  ⟨westTime_one_eq hL hk hpos hLn hz, (xk_neg_one_eq hL hk hpos hLn hz).2, ZwalkN_fst_tau hz hLn,
    (stage_LL_UL_before hpos).1, stage_UL_length_before hki hpos hLn,
    stage_succ_LL_length hk hki hpos hLn hz, (stage_succ_UL hk hki hpos hLn hz).1,
    stage_succ_faceTypes hk hki hpos hLn hz, (xk_neg_one_eq hL hk hpos hLn hz).1,
    xWest_one_eq hL hk hpos hLn hz, endId_false _ _,
    yVtx_J_eq hL hR hk hki hpos hLn hz, edgeEnd_left_last_true hL hR hk hki hpos hLn hz,
    fun _ hm => leftPathHalf_eq_UL hL hR hk hki hpos hLn hz hm⟩

end Stage

section Bridge

/-- `E^k_{ij}` gives the stage data (`n = τ - 1`) of the one-sided walk. -/
theorem exists_stage_of_mem_EEvent {k i j : ℕ} (hk : 1 ≤ k) (hki : k ≤ i) {ξ : ℤ → Step}
    (h : ξ ∈ BipolarUniversality.EEvent k i j) :
    ∃ n : ℕ, (∀ m ≤ n, 0 ≤ (ZwalkN (shiftSeq ξ 0) m).1) ∧
      (ZwalkN (shiftSeq ξ 0) n).1 = (i : ℤ) - k ∧ shiftSeq ξ 0 n = Step.face i j ∧
      tauNeg ξ = ((n + 1 : ℕ) : ℕ∞) := by
  have h' := (mem_EEvent_iff k i j hk hki ξ).1 h
  obtain ⟨n, ⟨hB1, hB2⟩, hface⟩ := Set.mem_iUnion.1 h'
  have e : ∀ m, BipolarBusemann.Infrastructure.Walk.Fluct.walkSum m (Lseq (shiftSeq ξ 0)) =
      (ZwalkN (shiftSeq ξ 0) m).1 := fun m => walkSum_Lincr _ m
  have hpos : ∀ m ≤ n, 0 ≤ (ZwalkN (shiftSeq ξ 0) m).1 := fun m hm => by
    rw [← e]; exact hB1 m hm
  have hLn : (ZwalkN (shiftSeq ξ 0) n).1 = (i : ℤ) - k := by
    rw [← e]
    rw [show BipolarBusemann.Infrastructure.Walk.Fluct.walkSum n (Lseq (shiftSeq ξ 0)) = ((i - k : ℕ) : ℤ) from hB2]
    omega
  have hz : shiftSeq ξ 0 n = Step.face i j := hface
  refine ⟨n, hpos, hLn, hz, ?_⟩
  have hL1 : (ZwalkN (shiftSeq ξ 0) (n + 1)).1 = -(k : ℤ) := by
    rw [ZwalkN_fst_succ_of_face hz, hLn]; ring
  refine (tauNeg_eq_natCast_iff ξ (n + 1)).2 ⟨by omega, ?_, fun m hm1 hm2 => ?_⟩
  · rw [Zwalk_fst_natCast, e, hL1]; omega
  · rw [Zwalk_fst_natCast, e]; exact hpos m (by omega)

/-- Almost surely `L` and `R` of `shiftSeq ξ 0` are unbounded below. -/
theorem ae_hL_hR (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, (∀ c : ℤ, ∃ m, (ZwalkN (shiftSeq ξ 0) m).1 ≤ c) ∧
      (∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ 0) m ≤ c) := by
  filter_upwards [BipolarBusemann.Internal.LocalLimit.Exhaust.ae_oscZ W] with ξ h
  exact ⟨hL_of_oscZ h, hR_of_oscZ h⟩

/-- `tauNeg ξ = westTime 1 (shiftSeq ξ 0) = tauStop (-1) (shiftSeq ξ 0)` on `E^k_{ij}` (given `hL`). -/
theorem tauNeg_eq_westTime {k i j : ℕ} (hk : 1 ≤ k) (hki : k ≤ i) {ξ : ℤ → Step}
    (hL : ∀ c : ℤ, ∃ m, (ZwalkN (shiftSeq ξ 0) m).1 ≤ c)
    (h : ξ ∈ BipolarUniversality.EEvent k i j) :
    tauNeg ξ = westTime 1 (shiftSeq ξ 0) ∧ tauNeg ξ = tauStop (-1) (shiftSeq ξ 0) := by
  obtain ⟨n, hpos, hLn, hz, ht⟩ := exists_stage_of_mem_EEvent hk hki h
  have h1 := westTime_one_eq hL hk hpos hLn hz
  refine ⟨ht.trans h1.symm, ?_⟩
  unfold tauStop
  simp only [show ((-1 : ℤ) < 0) from by omega, ite_true, show (-(-1 : ℤ)).toNat = 1 from rfl]
  exact ht.trans h1.symm

/-- Almost surely, every event `E^k_{ij}` provides the stage data. -/
theorem ae_stageTau (W : Weights) :
    ∀ᵐ ξ ∂W.lawZ, (∀ c : ℤ, ∃ m, (ZwalkN (shiftSeq ξ 0) m).1 ≤ c) ∧
      (∀ c : ℤ, ∃ m, Rw2 (shiftSeq ξ 0) m ≤ c) ∧
      ∀ k i j : ℕ, 1 ≤ k → k ≤ i → ξ ∈ BipolarUniversality.EEvent k i j →
        ∃ n : ℕ, (∀ m ≤ n, 0 ≤ (ZwalkN (shiftSeq ξ 0) m).1) ∧
          (ZwalkN (shiftSeq ξ 0) n).1 = (i : ℤ) - k ∧ shiftSeq ξ 0 n = Step.face i j ∧
          tauNeg ξ = ((n + 1 : ℕ) : ℕ∞) := by
  filter_upwards [ae_hL_hR W] with ξ h
  exact ⟨h.1, h.2, fun k i j hk hki hξ => exists_stage_of_mem_EEvent hk hki hξ⟩

end Bridge


end BipolarUniversality.FuncEq
end
