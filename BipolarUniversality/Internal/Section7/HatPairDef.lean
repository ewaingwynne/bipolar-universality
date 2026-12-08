module

public import Mathlib
public import BipolarBusemann.Frozen.Infinite.stageN
public import BipolarBusemann.Frozen.Infinite.leftBdyVtx
public import BipolarBusemann.Frozen.Infinite.endId
public import BipolarBusemann.Frozen.Walk.ZwalkN
public import BipolarBusemann.Frozen.KMSW.KReps
public import BipolarUniversality.Frozen.Defs.MRightMarked

/-!
# Section 7: the hat pair `(M̂(r), ẑ(r))` of the quadrant walk (Lemma 7.4, statement objects)

`paper.txt:L4880-4895` (Lemma 7.4).  For the quadrant walk `ζ` with increments `ζ 0, ζ 1, …`:

* `hatTauR r ζ = τ̂_r^R`, the first time `n` with `R̂(n) = -r`;
* `M̂(r)` is the state `stageN ζ k` with `k + 1 = τ̂_r^R` (the KMSW image of `Ẑ|[0, τ̂ - 1]`, which has
  `k` steps);
* `ulVtx s i`, `0 ≤ i ≤ |UL|`, is the `i`-th vertex of the upper-left boundary of the state `s`
  (counted from the source side), and `zHatIdx ζ s` the index of `ẑ`: the last vertex of the upper-left
  boundary of `s` that also lies on the left boundary of the quadrant map built from `ζ`;
* `HatPairIs r ζ p`: the marked class of `(M̂(r), ẑ(r))` is `p`; the mark is the distance of `ẑ` from the
  sink along the left boundary, i.e. `|UL| - zHatIdx`.
-/

@[expose] public section

noncomputable section

namespace BipolarUniversality.Section7

open BipolarBusemann

/-- `τ̂_r^R = min {n ≥ 0 : R̂(n) = -r}` for the quadrant walk `ζ`. -/
def hatTauR (r : ℕ) (ζ : ℕ → Step) : ℕ∞ :=
  ⨅ n ∈ {n : ℕ | (ZwalkN ζ n).2 = -(r : ℤ)}, (n : ℕ∞)

/-- The `i`-th vertex (`0 ≤ i ≤ |UL|`) of the upper-left boundary of a state. -/
def ulVtx (s : KState) (i : ℕ) : Option ℕ :=
  if i = 0 then (s.UL[0]?).map fun e => (s.edge e).tail
  else (s.UL[i - 1]?).map fun e => (s.edge e).head

/-- Index (from the source) of `ẑ`: the last vertex of the upper-left boundary of the state which is on the
left boundary of the quadrant map built from `ζ`. -/
def zHatIdx (ζ : ℕ → Step) (s : KState) : ℕ :=
  sSup {i : ℕ | ∃ v, ulVtx s i = some v ∧ ∃ m, leftBdyVtx ζ m = some v}

/-- `(M̂(r), ẑ(r))` of the quadrant walk `ζ` is the pair `p`: the class of `M̂(r)` is `p.2.2.1` and the
distance from `ẑ(r)` to the sink along the left boundary is `p.2.2.2`. -/
def HatPairIs (r : ℕ) (ζ : ℕ → Step) (p : MRightMarked r) : Prop :=
  ∃ k : ℕ, hatTauR r ζ = ((k + 1 : ℕ) : ℕ∞) ∧ KReps (stageN ζ k) p.2.2.1 ∧
    (stageN ζ k).UL.length - zHatIdx ζ (stageN ζ k) = (p.2.2.2 : ℕ)

end BipolarUniversality.Section7

end
