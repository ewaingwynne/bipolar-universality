module

public import Mathlib
public import BipolarUniversality.Internal.Section7.HatRevReflClass
public import BipolarUniversality.Frozen.Defs.uTiltedMass

/-!
# Section 7: reversal + reflection on marked pairs and the tilted mass (Lemma 7.8, Step 2)

`revReflMarked` acts on `MRightMarked r` by `revReflClass` on the class and `Fin.rev` on the mark (the marked
vertex at distance `j` from the sink goes to the vertex at distance `ℓ - j` from the new sink, since the left
boundary is traversed in the opposite direction).  The mass `uTiltedMass` changes only through the mark law:
`uTiltedMass W (revReflMarked p) = uJump W (ℓ - j) * (c^n ∏ ω^f)` against `uJump W j * (c^n ∏ ω^f)`.
-/

@[expose] public section

namespace BipolarUniversality.Section7

open BipolarBusemann BipolarUniversality

/-- Reversal + reflection of a marked pair. -/
noncomputable def revReflMarked {r : ℕ} : MRightMarked r → MRightMarked r :=
  fun p => ⟨p.1, p.2.1, revReflClass p.2.2.1, Fin.rev p.2.2.2⟩

theorem revReflMarked_involutive {r : ℕ} : Function.Involutive (revReflMarked (r := r)) := by
  rintro ⟨n, ℓ, c, j⟩
  simp only [revReflMarked, revReflClass_revReflClass, Fin.rev_rev]
  rfl

theorem uTiltedMass_revReflMarked (W : Weights) {r : ℕ} (p : MRightMarked r) :
    uTiltedMass W (revReflMarked p) =
      uJump W (p.2.1 - (p.2.2.2 : ℕ)) * (W.c ^ p.1 * (weight W.ω p.2.2.1 : ENNReal)) := by
  obtain ⟨n, ℓ, c, j⟩ := p
  simp only [uTiltedMass, revReflMarked, weight_revReflClass, Fin.val_rev]
  have : ℓ + 1 - ((j : ℕ) + 1) = ℓ - j := by omega
  rw [this, mul_assoc]

theorem uTiltedMass_eq_jump_mul (W : Weights) {r : ℕ} (p : MRightMarked r) :
    uTiltedMass W p = uJump W (p.2.2.2 : ℕ) * (W.c ^ p.1 * (weight W.ω p.2.2.1 : ENNReal)) := by
  simp only [uTiltedMass, mul_assoc]

end BipolarUniversality.Section7

end
