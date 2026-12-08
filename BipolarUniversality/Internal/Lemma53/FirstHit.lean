module

public import BipolarBusemann.Frozen.Busemann.IsBusemann
public import BipolarBusemann.Frozen.Busemann.XDPKind_fin_opt

/-!
# Lemma 5.3, Step 1 (algebraic part): `U(0) - U(1) ≤ T` from a bound on first-hit segments

A planarity-free reduction of the length computation of the paper's Step 1.  Let `U` be a Busemann function
for the longest directed path distance along `u : ℤ → V`, `1 ∈ K`, and let `R v` mean that `v` is reachable
from `u 1`.  Call a directed path `q` from `u 0` an *`R`-avoiding path* (`APath R q`) if all its vertices
except the last one are not `R`.  If every `R`-avoiding path from `u 0` that ends in an `R`-vertex has length
`≤ T`, then `U 0 - U 1 ≤ T`.

Indeed, for large `j` (admissible `w`), a longest path `p` from `u 0` to `w j` ends in an `R`-vertex; split it
at its first `R`-vertex `b` as `q ++ p₂`; then `LDP(u 1, w j) ≥ |p₂|` (as `u 1` reaches `b`), so
`LDP(u 0, w j) - LDP(u 1, w j) ≤ |q| ≤ T`.  The paper's `w` (first hit of `β₁ᵛ`) is replaced by the first
vertex reachable from `x₁`, which avoids any use of leftmost paths in this step.
-/

@[expose] public section

namespace BipolarUniversality.Lemma53

open Quiver BipolarBusemann

variable {V : Type*} [Quiver V]

/-- The initial segment of the path `b` of length `i`. -/
theorem exists_path_along (b : ℕ → V) (hb : ∀ i, Nonempty (b i ⟶ b (i + 1))) (i : ℕ) :
    ∃ r : Path (b 0) (b i), r.length = i := by
  induction i with
  | zero => exact ⟨.nil, rfl⟩
  | succ i ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨e⟩ := hb i
    exact ⟨r.cons e, by simp [Quiver.Path.length, hr]⟩

theorem exists_path_along' (b : ℕ → V) (hb : ∀ i, Nonempty (b i ⟶ b (i + 1))) (a : V)
    (ha : b 0 = a) (i : ℕ) : ∃ r : Path a (b i), r.length = i := by
  subst ha
  exact exists_path_along b hb i

/-- A finite value of `fin?` for the longest distance is the length of a path. -/
theorem exists_path_of_fin_ldp {a c : V} {n : ℕ} (h : XDPKind.ldp.fin? a c = some n) :
    ∃ p : Path a c, p.length = n := by
  classical
  unfold XDPKind.fin? at h
  split_ifs at h with hex
  · have hd := hex.choose_spec
    simp only [Option.some.injEq] at h
    rw [h] at hd
    change DirectedDistances.ldp a c = _ at hd
    rcases DirectedDistances.ldp_trichotomy a c with ⟨-, hbot⟩ | ⟨-, -, p, hp, -⟩ | ⟨-, htop⟩
    · rw [hbot] at hd; exact absurd hd (by simp)
    · refine ⟨p, ?_⟩
      rw [hp] at hd
      exact_mod_cast hd
    · rw [htop] at hd
      have h2 : ((⊤ : ℕ∞) : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) := hd
      exact absurd (WithBot.coe_injective h2) (ENat.top_ne_natCast n)

/-- A path gives a lower bound for the finite value of `fin?`. -/
theorem le_of_path_fin_ldp {a c : V} {n : ℕ} (h : XDPKind.ldp.fin? a c = some n) (p : Path a c) :
    p.length ≤ n := by
  classical
  unfold XDPKind.fin? at h
  split_ifs at h with hex
  · have hd := hex.choose_spec
    simp only [Option.some.injEq] at h
    rw [h] at hd
    change DirectedDistances.ldp a c = _ at hd
    have := DirectedDistances.length_le_ldp p
    rw [hd] at this
    exact_mod_cast this

/-- A directed path all of whose vertices except the last one violate `R` (`R` is intended to be
downward closed along arrows, i.e. "reachable from `x₁`"). -/
def APath (R : V → Prop) : ∀ {a c : V}, Path a c → Prop
  | _, _, .nil => True
  | _, _, .cons (b := b) q _ => APath R q ∧ ¬ R b

@[simp] theorem aPath_nil (R : V → Prop) (a : V) : APath R (Path.nil : Path a a) = True := by
  simp [APath]

@[simp] theorem aPath_cons (R : V → Prop) {a b c : V} (q : Path a b) (e : b ⟶ c) :
    APath R (q.cons e) = (APath R q ∧ ¬ R b) := by
  simp [APath]

/-- If `R` is closed along arrows and the endpoint violates `R`, all vertices violate `R`. -/
theorem aPath_of_not (R : V → Prop) (hR : ∀ {x y : V}, (x ⟶ y) → R x → R y) {a c : V}
    (p : Path a c) (hc : ¬ R c) : APath R p := by
  induction p with
  | nil => simp
  | @cons b c' p e ih =>
    have hb : ¬ R b := fun h => hc (hR e h)
    rw [aPath_cons]
    exact ⟨ih hb, hb⟩

/-- Split a path ending in an `R`-vertex at its first `R`-vertex. -/
theorem exists_split_first (R : V → Prop) (hR : ∀ {x y : V}, (x ⟶ y) → R x → R y) {a c : V}
    (p : Path a c) (hc : R c) :
    ∃ (b : V) (q : Path a b) (p₂ : Path b c), R b ∧ APath R q ∧ p = q.comp p₂ := by
  induction p with
  | nil => exact ⟨a, .nil, .nil, hc, by simp, rfl⟩
  | @cons b c' p e ih =>
    by_cases hb : R b
    · obtain ⟨b₁, q, p₂, h1, h2, h3⟩ := ih hb
      exact ⟨b₁, q, p₂.cons e, h1, h2, by rw [h3]; rfl⟩
    · exact ⟨c', p.cons e, .nil, hc, by rw [aPath_cons]; exact ⟨aPath_of_not R hR p hb, hb⟩, rfl⟩

/-- **Step 1, algebraic part.**  See the module docstring. -/
theorem busemann_sub_le_of_aPath {K : Set ℤ} {h0 : (0 : ℤ) ∈ K} {u : ℤ → V} {U : K → ℤ}
    (hU : IsBusemann XDPKind.ldp K h0 u U) (h1 : (1 : ℤ) ∈ K) {w : ℕ+ → V}
    (hw : Admissible K u w) (T : ℕ)
    (hT : ∀ (b : V) (q : Path (u 0) b), Nonempty (Path (u 1) b) →
      APath (fun v => Nonempty (Path (u 1) v)) q → q.length ≤ T) :
    U ⟨0, h0⟩ - U ⟨1, h1⟩ ≤ T := by
  obtain ⟨j, ⟨hreach⟩, m, n, hm, hn, hUd⟩ :=
    ((hw.2 1 h1).and (hU.2 _ hw ⟨0, h0⟩ ⟨1, h1⟩)).exists
  obtain ⟨p, hp⟩ := exists_path_of_fin_ldp hn
  have hR : ∀ {x y : V}, (x ⟶ y) → Nonempty (Path (u 1) x) → Nonempty (Path (u 1) y) :=
    fun e ⟨r⟩ => ⟨r.cons e⟩
  obtain ⟨b, q, p₂, hb, hq, hpq⟩ := exists_split_first _ hR p ⟨hreach⟩
  obtain ⟨r⟩ := hb
  have hle := le_of_path_fin_ldp hm (r.comp p₂)
  rw [Quiver.Path.length_comp] at hle
  have hqT := hT b q ⟨r⟩ hq
  have hpl : p.length = q.length + p₂.length := by rw [hpq, Quiver.Path.length_comp]
  have : U ⟨1, h1⟩ - U ⟨0, h0⟩ = (m : ℤ) - n := hUd
  omega

/-- ENat form: if every `R`-avoiding path from `u 0` to an `R`-vertex has length `≤ N`, then
`n ≤ U 0 - U 1` implies `n ≤ N`. -/
theorem nat_le_of_busemann_aPath {K : Set ℤ} {h0 : (0 : ℤ) ∈ K} {u : ℤ → V} {U : K → ℤ}
    (hU : IsBusemann XDPKind.ldp K h0 u U) (h1 : (1 : ℤ) ∈ K) {w : ℕ+ → V}
    (hw : Admissible K u w) (N : ℕ∞)
    (hT : ∀ (b : V) (q : Path (u 0) b), Nonempty (Path (u 1) b) →
      APath (fun v => Nonempty (Path (u 1) v)) q → (q.length : ℕ∞) ≤ N) (n : ℕ)
    (hn : (n : ℤ) ≤ U ⟨0, h0⟩ - U ⟨1, h1⟩) : (n : ℕ∞) ≤ N := by
  rcases eq_or_ne N ⊤ with rfl | hN
  · exact le_top
  · obtain ⟨T, rfl⟩ := ENat.ne_top_iff_exists.1 hN
    have hT' : ∀ (b : V) (q : Path (u 0) b), Nonempty (Path (u 1) b) →
        APath (fun v => Nonempty (Path (u 1) v)) q → q.length ≤ T := fun b q h hq => by
      exact_mod_cast hT b q h hq
    have := busemann_sub_le_of_aPath hU h1 hw T hT'
    exact_mod_cast (by omega : n ≤ T)

end BipolarUniversality.Lemma53
