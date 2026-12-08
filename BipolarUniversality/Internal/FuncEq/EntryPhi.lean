/-
Universality of directed distances in bipolar-oriented planar maps: a Lean formalization.
-/
module

public import BipolarUniversality.Internal.FuncEq.BCEntry

/-!
# Prefix dependence of the entry data and the entry value `phiVal` (packets P5/P9, part 1)

* `dist_past_congr`: distances in the past map `PastHP ζ n` depend only on the first `n` steps of `ζ`
  (the arrows of `PastHP ζ n` are the `λ_j`, `j ≤ n`, with endpoints `endId ζ j _`).
* `entryLen`, `entryC`, `entryLen_congr`, `entryC_congr`: `ℓ = |UR(m_n)|` and the past distances
  `c_s = XDP_{PastHP ζ n}(x_0, u_s)` are functions of the first `n` steps.
* `optRange_add_nat`, `phiVal`, `phiVal_eq`: the entry value
  `A = opt_{s ≤ ℓ} [c_s + δ_s]` is a function `phiVal X ℓ c δ` of `(ℓ, c, δ|_{≤ ℓ})`, and every solution
  `(N, p)` of `p = opt_{s ≤ ℓ} [c_s + (N + δ_s)]` (with `N + δ_s ≥ 0`) has `p - N = phiVal X ℓ c δ`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.FuncEq

open BipolarBusemann BipolarBusemann.Internal.Section4 BipolarBusemann.Internal.Quadrant Quiver
  BipolarBusemann.Infrastructure.Walk

theorem stageN_congr {ζ ζ' : ℕ → Step} {m : ℕ} (h : ∀ i < m, ζ i = ζ' i) :
    stageN ζ m = stageN ζ' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show (stageN ζ m).step (ζ m) = (stageN ζ' m).step (ζ' m)
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem endId_congr {ζ ζ' : ℕ → Step} {m j : ℕ} (hj : j ≤ m) (h : ∀ i < m, ζ i = ζ' i) (σ : Bool) :
    endId ζ j σ = endId ζ' j σ := by
  unfold endId
  rw [stageN_congr (m := j) (fun i hi => h i (by omega))]

theorem nonempty_past_iff (ζ : ℕ → Step) (n : ℕ) (x y : ℕ) :
    Nonempty (@Quiver.Hom (PastHP ζ n) _ x y) ↔ ∃ j ≤ n, endId ζ j false = x ∧ endId ζ j true = y := by
  constructor
  · rintro ⟨⟨e, j, hj, hje⟩⟩
    have h1 := e.2.2.1
    have h2 := e.2.2.2
    rw [hje, edgeEnd_lamId] at h1 h2
    exact ⟨j, hj, Option.some.inj h1, Option.some.inj h2⟩
  · rintro ⟨j, hj, h1, h2⟩
    exact ⟨⟨⟨lamId ζ j, ⟨j, rfl⟩, by rw [edgeEnd_lamId, h1]; rfl, by rw [edgeEnd_lamId, h2]; rfl⟩,
      j, hj, rfl⟩⟩

/-- Distances in the past map `PastHP ζ n` depend only on the first `n` steps. -/
theorem dist_past_congr {ζ ζ' : ℕ → Step} {n : ℕ} (h : ∀ i < n, ζ i = ζ' i) (X : XDPKind) (a b : ℕ) :
    XDPKind.dist (V := PastHP ζ n) X a b = XDPKind.dist (V := PastHP ζ' n) X a b := by
  have key : ReachClosedFrom (V := PastHP ζ n) (W := PastHP ζ' n) (fun x => (x : ℕ)) (a : ℕ) := by
    refine ⟨fun x y hxy => hxy, fun x y hxy => ?_, fun b _ d hd => ⟨d, rfl, ?_⟩⟩
    · obtain ⟨j, hj, h1, h2⟩ := (nonempty_past_iff ζ n x y).1 hxy
      exact (nonempty_past_iff ζ' n x y).2
        ⟨j, hj, by rw [← endId_congr hj h]; exact h1, by rw [← endId_congr hj h]; exact h2⟩
    · obtain ⟨j, hj, h1, h2⟩ := (nonempty_past_iff ζ' n b d).1 hd
      exact (nonempty_past_iff ζ n b d).2
        ⟨j, hj, by rw [endId_congr hj h]; exact h1, by rw [endId_congr hj h]; exact h2⟩
  exact (key.dist_eq X b).symm


/-- `ℓ = |UR(m_n)|`. -/
def entryLen (ζ : ℕ → Step) (n : ℕ) : ℕ := (stageN ζ n).UR.length

/-- `c_s = XDP_{PastHP ζ n}(x_0, u_s)`, `u_s = (urV m_n)[s]`. -/
def entryC (X : XDPKind) (ζ : ℕ → Step) (n : ℕ) (s : ℕ) : WithBot ℕ∞ :=
  XDPKind.dist (V := PastHP ζ n) X (hpOf ζ 0) ((entryVtx ζ n)[s]?.getD 0)

theorem entryLen_congr {ζ ζ' : ℕ → Step} {n : ℕ} (h : ∀ i < n, ζ i = ζ' i) :
    entryLen ζ n = entryLen ζ' n := by
  unfold entryLen; rw [stageN_congr h]

theorem entryC_congr {ζ ζ' : ℕ → Step} {n : ℕ} (h : ∀ i < n, ζ i = ζ' i) (X : XDPKind) (s : ℕ) :
    entryC X ζ n s = entryC X ζ' n s := by
  unfold entryC entryVtx
  rw [stageN_congr h]
  exact dist_past_congr h X _ _

theorem optRange_add_nat (X : XDPKind) (ℓ : ℕ) (f : ℕ → WithBot ℕ∞) (d : ℕ) :
    optRange X ℓ f + (((d : ℕ∞)) : WithBot ℕ∞) = optRange X ℓ (fun s => f s + (((d : ℕ∞)) : WithBot ℕ∞)) := by
  induction ℓ with
  | zero => cases X <;> simp [optRange]
  | succ ℓ ih =>
    cases X <;> simp only [optRange] at ih ⊢ <;> rw [Finset.range_add_one]
    · rw [Finset.sup_insert, Finset.sup_insert, ← ih]; exact (max_add_add_right _ _ _).symm
    · rw [Finset.inf_insert, Finset.inf_insert, ← ih]; exact (min_add_add_right _ _ _).symm

theorem optRange_congr (X : XDPKind) (ℓ : ℕ) {f g : ℕ → WithBot ℕ∞} (h : ∀ s ≤ ℓ, f s = g s) :
    optRange X ℓ f = optRange X ℓ g := by
  cases X
  · exact Finset.sup_congr rfl fun s hs => h s (by simpa [Nat.lt_succ_iff] using hs)
  · exact Finset.inf_congr rfl fun s hs => h s (by simpa [Nat.lt_succ_iff] using hs)

theorem exists_of_add_nat_eq {x : WithBot ℕ∞} {d p : ℕ}
    (h : x + (((d : ℕ∞)) : WithBot ℕ∞) = (((p : ℕ∞)) : WithBot ℕ∞)) :
    ∃ q : ℕ, x = (((q : ℕ∞)) : WithBot ℕ∞) ∧ q + d = p := by
  induction x using WithBot.recBotCoe with
  | bot => simp at h
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exact absurd (WithBot.coe_injective (show ((⊤ : ℕ∞) : WithBot ℕ∞) = ((p : ℕ∞) : WithBot ℕ∞) from h))
        (ENat.top_ne_natCast p)
    | coe q =>
      refine ⟨q, rfl, ?_⟩
      have : (((q + d : ℕ) : ℕ∞) : WithBot ℕ∞) = (((p : ℕ∞)) : WithBot ℕ∞) := by
        rw [← h]; push_cast; rfl
      exact_mod_cast this

/-- The window offset `M`. -/
def phiOff (ℓ : ℕ) (δ : ℕ → ℤ) : ℕ := ∑ t ∈ Finset.range (ℓ + 1), (δ t).natAbs

/-- The entry value `A = opt_{s ≤ ℓ} [c_s + δ_s]`, computed with a large enough offset. -/
def phiVal (X : XDPKind) (ℓ : ℕ) (c : ℕ → WithBot ℕ∞) (δ : ℕ → ℤ) : ℤ :=
  ((WithBot.unbotD 0 (optRange X ℓ (fun s =>
    c s + ((((phiOff ℓ δ : ℕ) : ℤ) + δ s).toNat : ℕ∞)))).toNat : ℤ) - (phiOff ℓ δ : ℕ)

theorem phiVal_eq {X : XDPKind} {ℓ : ℕ} {c : ℕ → WithBot ℕ∞} {δ : ℕ → ℤ} {N p : ℕ}
    (hnn : ∀ s ≤ ℓ, 0 ≤ (N : ℤ) + δ s)
    (hp : optRange X ℓ (fun s => c s + ((((N : ℤ) + δ s).toNat : ℕ) : ℕ∞)) = (((p : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    (p : ℤ) - N = phiVal X ℓ c δ := by
  have hM : ∀ s ≤ ℓ, 0 ≤ ((phiOff ℓ δ : ℕ) : ℤ) + δ s := fun s hs => by
    have : (δ s).natAbs ≤ phiOff ℓ δ :=
      Finset.single_le_sum (f := fun t => (δ t).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    omega
  unfold phiVal
  set M := phiOff ℓ δ with hMdef
  have hshift : ∀ d : ℕ, (∀ s ≤ ℓ, ((M : ℤ) + δ s).toNat = ((N : ℤ) + δ s).toNat + d) →
      optRange X ℓ (fun s => c s + ((((M : ℤ) + δ s).toNat : ℕ) : ℕ∞)) =
        optRange X ℓ (fun s => c s + ((((N : ℤ) + δ s).toNat : ℕ) : ℕ∞)) + (((d : ℕ∞)) : WithBot ℕ∞) := by
    intro d hd
    rw [optRange_add_nat]
    refine optRange_congr X ℓ fun s hs => ?_
    rw [hd s hs]
    simp [add_assoc, WithBot.coe_add]
  have hshift' : ∀ d : ℕ, (∀ s ≤ ℓ, ((N : ℤ) + δ s).toNat = ((M : ℤ) + δ s).toNat + d) →
      optRange X ℓ (fun s => c s + ((((N : ℤ) + δ s).toNat : ℕ) : ℕ∞)) =
        optRange X ℓ (fun s => c s + ((((M : ℤ) + δ s).toNat : ℕ) : ℕ∞)) + (((d : ℕ∞)) : WithBot ℕ∞) := by
    intro d hd
    rw [optRange_add_nat]
    refine optRange_congr X ℓ fun s hs => ?_
    rw [hd s hs]
    simp [add_assoc, WithBot.coe_add]
  rcases le_or_gt N M with hNM | hNM
  · have e := hshift (M - N) (fun s hs => by have := hnn s hs; omega)
    rw [hp] at e
    have e' : optRange X ℓ (fun s => c s + ((((M : ℤ) + δ s).toNat : ℕ) : ℕ∞)) =
        ((((p + (M - N) : ℕ) : ℕ∞)) : WithBot ℕ∞) := by
      rw [e]; push_cast; rfl
    rw [e']
    simp only [WithBot.unbotD_coe, ENat.toNat_natCast]
    omega
  · have e := hshift' (N - M) (fun s hs => by have := hM s hs; omega)
    rw [hp] at e
    obtain ⟨q, hq, hqp⟩ := exists_of_add_nat_eq e.symm
    rw [hq]
    simp
    omega

end BipolarUniversality.FuncEq
end
