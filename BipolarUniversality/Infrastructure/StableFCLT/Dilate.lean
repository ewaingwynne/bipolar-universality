module

public import BipolarUniversality.Infrastructure.StableFCLT.Basic

import all DirectedDistances.Probability.SkorokhodJ1WholeLineLocal
import Mathlib.Tactic.Positivity

/-!
# Local J1 estimates for the time dilation of a whole-line path (packet P10)

New file (the UST project only treats integer scales; no counterpart).  If `g t = a^{-c} f (a t)`
with `1 ≤ a ≤ 2`, then the local J1 distance between `g` and `f` is controlled by `a - 1`, by
`1 - a^{-c}` and by a bound `M` of `f` on a fixed window (`dist_dilate_le`).  The explicit
piecewise linear time change fixing both window endpoints is `dilProfile`.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open DirectedDistances.Probability

namespace BipolarUniversality.StableFCLT

@[expose] public section

noncomputable section

/-- The Billingsley cutoff is `1`-Lipschitz. -/
theorem wholeLineJ1Cutoff_sub_le (m : ℕ) (s t : ℝ) :
    |wholeLineJ1Cutoff m s - wholeLineJ1Cutoff m t| ≤ |s - t| := by
  unfold wholeLineJ1Cutoff
  have h1 : |(max 0 (min 1 ((m : ℝ) + 1 - |s|))) - max 0 (min 1 ((m : ℝ) + 1 - |t|))| ≤
      |min 1 ((m : ℝ) + 1 - |s|) - min 1 ((m : ℝ) + 1 - |t|)| := by
    rw [max_comm 0, max_comm 0 (min 1 _)]
    exact abs_max_sub_max_le_abs _ _ _
  have h2 : |min 1 ((m : ℝ) + 1 - |s|) - min 1 ((m : ℝ) + 1 - |t|)| ≤
      |((m : ℝ) + 1 - |s|) - ((m : ℝ) + 1 - |t|)| := by
    refine (abs_min_sub_min_le_max 1 _ 1 _).trans ?_
    simp
  have h3 : |((m : ℝ) + 1 - |s|) - ((m : ℝ) + 1 - |t|)| ≤ |s - t| := by
    rw [show ((m : ℝ) + 1 - |s|) - ((m : ℝ) + 1 - |t|) = |t| - |s| by ring]
    exact abs_abs_sub_abs_le_abs_sub t s |>.trans (by rw [abs_sub_comm])
  exact h1.trans (h2.trans h3)

/-- The cutoff takes values in `[0, 1]`. -/
theorem wholeLineJ1Cutoff_mem (m : ℕ) (t : ℝ) :
    0 ≤ wholeLineJ1Cutoff m t ∧ wholeLineJ1Cutoff m t ≤ 1 := by
  unfold wholeLineJ1Cutoff
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Away from the center the cutoff is small: `|x| ≥ s` gives `cut x ≤ (m+1) - s`. -/
theorem wholeLineJ1Cutoff_le_of_le_abs (m : ℕ) {x s : ℝ} (hs : s ≤ ((m : ℝ) + 1))
    (hx : s ≤ |x|) : wholeLineJ1Cutoff m x ≤ ((m : ℝ) + 1) - s := by
  unfold wholeLineJ1Cutoff
  exact max_le (by linarith) ((min_le_right _ _).trans (by linarith))

/-- The odd piecewise linear profile: slope `a` on `|t| ≤ r/a²`, slope `a/(a+1)` elsewhere on
`[-r, r]`, fixing `±r`. -/
def dilProfile (a r t : ℝ) : ℝ :=
  a / (a + 1) * (t + a * max (-(r / a ^ 2)) (min (r / a ^ 2) t))

section Profile

variable {a r : ℝ}

theorem div_sq_le_self (ha : 1 ≤ a) (hr : 0 < r) : r / a ^ 2 ≤ r := by
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith [mul_nonneg hr.le (show (0 : ℝ) ≤ a ^ 2 - 1 by nlinarith)]

theorem dilProfile_continuous (a r : ℝ) : Continuous (dilProfile a r) := by
  unfold dilProfile; fun_prop

theorem dilProfile_strictMono (ha : 1 ≤ a) (r : ℝ) : StrictMono (dilProfile a r) := by
  have hc : Monotone (fun t : ℝ => max (-(r / a ^ 2)) (min (r / a ^ 2) t)) :=
    fun x y hxy => max_le_max le_rfl (min_le_min le_rfl hxy)
  have h1 : StrictMono (fun t : ℝ => t + a * max (-(r / a ^ 2)) (min (r / a ^ 2) t)) :=
    StrictMono.add_monotone strictMono_id (fun x y hxy => mul_le_mul_of_nonneg_left (hc hxy)
      (by linarith))
  have hpos : 0 < a / (a + 1) := by positivity
  intro x y hxy
  exact mul_lt_mul_of_pos_left (h1 hxy) hpos

theorem dilProfile_mid (ha : 1 ≤ a) {t : ℝ} (ht : |t| ≤ r / a ^ 2) :
    dilProfile a r t = a * t := by
  have ha0 : 0 < a := by linarith
  have h := abs_le.mp ht
  unfold dilProfile
  rw [min_eq_right h.2, max_eq_right h.1]
  field_simp
  ring

theorem dilProfile_hi (ha : 1 ≤ a) (hr : 0 < r) {t : ℝ} (ht : r / a ^ 2 ≤ t) :
    dilProfile a r t = a / (a + 1) * (t + a * (r / a ^ 2)) := by
  have ha0 : 0 < a := by linarith
  have h0 : 0 ≤ r / a ^ 2 := by positivity
  unfold dilProfile
  rw [min_eq_left ht, max_eq_right (by linarith)]

theorem dilProfile_lo (ha : 1 ≤ a) (hr : 0 < r) {t : ℝ} (ht : t ≤ -(r / a ^ 2)) :
    dilProfile a r t = a / (a + 1) * (t - a * (r / a ^ 2)) := by
  have ha0 : 0 < a := by linarith
  have h0 : 0 ≤ r / a ^ 2 := by positivity
  unfold dilProfile
  rw [min_eq_right (by linarith), max_eq_left ht]
  ring

theorem dilProfile_self (ha : 1 ≤ a) (hr : 0 < r) : dilProfile a r r = r := by
  have ha0 : 0 < a := by linarith
  have h0 : r / a ^ 2 ≤ r := div_sq_le_self ha hr
  rw [dilProfile_hi ha hr h0]
  field_simp

theorem dilProfile_neg_self (ha : 1 ≤ a) (hr : 0 < r) : dilProfile a r (-r) = -r := by
  have ha0 : 0 < a := by linarith
  have h0 : r / a ^ 2 ≤ r := div_sq_le_self ha hr
  rw [dilProfile_lo ha hr (by linarith)]
  field_simp
  ring

/-- `|ψ t - t| ≤ (a-1) r` on `[-r, r]`. -/
theorem abs_dilProfile_sub_le (ha : 1 ≤ a) (hr : 0 < r) {t : ℝ} (ht : |t| ≤ r) :
    |dilProfile a r t - t| ≤ (a - 1) * r := by
  have ha0 : 0 < a := by linarith
  have hs0 : r / a ^ 2 ≤ r := div_sq_le_self ha hr
  have hrt := abs_le.mp ht
  have hbound : r * (1 - 1 / a ^ 2) / (a + 1) ≤ (a - 1) * r := by
    have : r * (1 - 1 / a ^ 2) / (a + 1) = r * (a - 1) / a ^ 2 := by field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]
    have : 0 ≤ (a - 1) * r := mul_nonneg (by linarith) hr.le
    nlinarith [mul_nonneg this (show (0:ℝ) ≤ a ^ 2 - 1 by nlinarith)]
  by_cases hmid : |t| ≤ r / a ^ 2
  · rw [dilProfile_mid ha hmid, show a * t - t = (a - 1) * t by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ a - 1)]
    exact mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ a - 1)
  · push Not at hmid
    rcases le_or_gt 0 t with h0 | h0
    · have hts : r / a ^ 2 ≤ t := by rw [abs_of_nonneg h0] at hmid; exact hmid.le
      rw [dilProfile_hi ha hr hts]
      have e : a / (a + 1) * (t + a * (r / a ^ 2)) - t = (r - t) / (a + 1) := by
        field_simp; ring
      rw [e, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
      refine le_trans ?_ hbound
      rw [div_le_div_iff_of_pos_right (by linarith)]
      have : r / a ^ 2 = r * (1 / a ^ 2) := by ring
      nlinarith
    · have hts : t ≤ -(r / a ^ 2) := by
        rw [abs_of_neg h0] at hmid; linarith
      rw [dilProfile_lo ha hr hts]
      have e : a / (a + 1) * (t - a * (r / a ^ 2)) - t = -((r + t) / (a + 1)) := by
        field_simp; ring
      rw [e, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
      refine le_trans ?_ hbound
      rw [div_le_div_iff_of_pos_right (by linarith)]
      have : r / a ^ 2 = r * (1 / a ^ 2) := by ring
      nlinarith

end Profile

/-- The dilation profile, shifted to window coordinates, is a time change of the window
`[0, 2 (m+1)]`. -/
theorem exists_dilTimeChange {a : ℝ} (ha : 1 ≤ a) (m : ℕ) :
    ∃ φ : J1TimeChange (2 * ((m : ℝ) + 1)), ∀ u : J1Window (2 * ((m : ℝ) + 1)),
      (φ u : ℝ) = dilProfile a ((m : ℝ) + 1) ((u : ℝ) - ((m : ℝ) + 1)) + ((m : ℝ) + 1) := by
  set r : ℝ := (m : ℝ) + 1 with hr_def
  have hr : 0 < r := by rw [hr_def]; positivity
  have hmono := dilProfile_strictMono ha r
  have hmem : ∀ u : J1Window (2 * r),
      0 ≤ dilProfile a r ((u : ℝ) - r) + r ∧ dilProfile a r ((u : ℝ) - r) + r ≤ 2 * r := by
    intro u
    have hu := u.2
    have h1 := hmono.monotone (show -r ≤ (u : ℝ) - r by linarith [hu.1])
    have h2 := hmono.monotone (show (u : ℝ) - r ≤ r by linarith [hu.2])
    rw [dilProfile_neg_self ha hr] at h1
    rw [dilProfile_self ha hr] at h2
    constructor <;> linarith
  let g : J1Window (2 * r) → J1Window (2 * r) :=
    fun u => ⟨dilProfile a r ((u : ℝ) - r) + r, hmem u⟩
  have hg : StrictMono g := by
    intro x y hxy
    have : (x : ℝ) < (y : ℝ) := hxy
    change dilProfile a r ((x : ℝ) - r) + r < dilProfile a r ((y : ℝ) - r) + r
    have := hmono (show (x : ℝ) - r < (y : ℝ) - r by linarith)
    linarith
  have hs : Function.Surjective g := by
    intro v
    have hv := v.2
    have hcont : ContinuousOn (fun x : ℝ => dilProfile a r x + r) (Icc (-r) r) :=
      ((dilProfile_continuous a r).add continuous_const).continuousOn
    have hsub : Icc (dilProfile a r (-r) + r) (dilProfile a r r + r) ⊆
        (fun x : ℝ => dilProfile a r x + r) '' Icc (-r) r :=
      intermediate_value_Icc (by linarith) hcont
    rw [dilProfile_neg_self ha hr, dilProfile_self ha hr] at hsub
    obtain ⟨x, hx, hxv⟩ := hsub (show (v : ℝ) ∈ Icc (-r + r) (r + r) from
      ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    refine ⟨⟨x + r, by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    apply Subtype.ext
    change dilProfile a r ((x + r) - r) + r = (v : ℝ)
    rw [add_sub_cancel_right]
    exact hxv
  exact ⟨hg.orderIsoOfSurjective g hs, fun u => rfl⟩

/-- Upper bound for the window J1 distance through an explicit time change. -/
theorem wholeLineJ1WindowDistance_le_of_timeChange (m : ℕ) (f g : WholeLineCadlag)
    (φ : J1TimeChange (2 * ((m : ℝ) + 1))) {δ : ℝ} (hδ : 0 ≤ δ)
    (h1 : ∀ u : J1Window (2 * ((m : ℝ) + 1)), |(φ u : ℝ) - (u : ℝ)| ≤ δ)
    (h2 : ∀ u : J1Window (2 * ((m : ℝ) + 1)),
      |wholeLineJ1Cutoff m ((φ u : ℝ) - ((m : ℝ) + 1)) * f.1 ((φ u : ℝ) - ((m : ℝ) + 1)) -
        wholeLineJ1Cutoff m ((u : ℝ) - ((m : ℝ) + 1)) * g.1 ((u : ℝ) - ((m : ℝ) + 1))| ≤ δ) :
    wholeLineJ1WindowDistance m f g ≤ δ := by
  unfold wholeLineJ1WindowDistance j1WindowDist
  have hbdd : BddBelow (Set.range fun ψ : J1TimeChange (2 * ((m : ℝ) + 1)) =>
      max (⨆ t : J1Window (2 * ((m : ℝ) + 1)), |((ψ t : ℝ) - (t : ℝ))|)
        (⨆ t : J1Window (2 * ((m : ℝ) + 1)),
          |(wholeLineJ1WindowPath m f).1 (ψ t) - (wholeLineJ1WindowPath m g).1 t|)) :=
    ⟨0, by
      rintro _ ⟨ψ, rfl⟩
      exact le_max_of_le_left (Real.iSup_nonneg fun _ => abs_nonneg _)⟩
  refine (ciInf_le hbdd φ).trans (max_le ?_ ?_)
  · exact Real.iSup_le (fun u => h1 u) hδ
  · exact Real.iSup_le (fun u => h2 u) hδ

section Value

variable {a r : ℝ}

theorem abs_dilProfile_le (ha : 1 ≤ a) (hr : 0 < r) {t : ℝ} (ht : |t| ≤ r) :
    |dilProfile a r t| ≤ r := by
  have hmono := dilProfile_strictMono ha r
  have hrt := abs_le.mp ht
  have h1 := hmono.monotone hrt.1
  have h2 := hmono.monotone hrt.2
  rw [dilProfile_neg_self ha hr] at h1
  rw [dilProfile_self ha hr] at h2
  exact abs_le.mpr ⟨h1, h2⟩

theorem le_abs_dilProfile (ha : 1 ≤ a) (hr : 0 < r) {t : ℝ} (ht : r / a ^ 2 ≤ |t|) :
    r / a ^ 2 ≤ |dilProfile a r t| := by
  have ha0 : 0 < a := by linarith
  have hmono := dilProfile_strictMono ha r
  have h0 : 0 ≤ r / a ^ 2 := by positivity
  have hs : r / a ^ 2 ≤ a * (r / a ^ 2) := by nlinarith
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h] at ht
    have h1 := hmono.monotone ht
    rw [dilProfile_mid ha (by rw [abs_of_nonneg h0])] at h1
    exact (hs.trans h1).trans (le_abs_self _)
  · rw [abs_of_neg h] at ht
    have h1 := hmono.monotone (show t ≤ -(r / a ^ 2) by linarith)
    have e : dilProfile a r (-(r / a ^ 2)) = -(a * (r / a ^ 2)) := by
      rw [dilProfile_mid ha (by rw [abs_neg, abs_of_nonneg h0])]; ring
    rw [e] at h1
    exact (hs.trans (by linarith : a * (r / a ^ 2) ≤ -dilProfile a r t)).trans (neg_le_abs _)

/-- Pointwise value comparison for the dilation time change. -/
theorem dilate_value_le (m : ℕ) (ha : 1 ≤ a) (ha2 : a ≤ 2) {c M : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M)
    (f : ℝ → ℝ) (hf : ∀ s : ℝ, |s| ≤ 2 * ((m : ℝ) + 1) → |f s| ≤ M) {t : ℝ}
    (ht : |t| ≤ (m : ℝ) + 1) :
    |wholeLineJ1Cutoff m (dilProfile a ((m : ℝ) + 1) t) * f (dilProfile a ((m : ℝ) + 1) t) -
        wholeLineJ1Cutoff m t * (a ^ (-c) * f (a * t))| ≤
      (6 * (a - 1) * ((m : ℝ) + 1) + (1 - a ^ (-c))) * M := by
  set r : ℝ := (m : ℝ) + 1 with hr_def
  have hr : 0 < r := by rw [hr_def]; positivity
  have ha0 : 0 < a := by linarith
  have hac1 : a ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by linarith)
  have hac0 : 0 ≤ a ^ (-c) := by positivity
  have hs0 : r / a ^ 2 ≤ r := div_sq_le_self ha hr
  have hsum : 0 ≤ (1 - a ^ (-c)) * M := mul_nonneg (by linarith) hM
  have hcut := wholeLineJ1Cutoff_mem m
  by_cases hmid : |t| ≤ r / a ^ 2
  · rw [dilProfile_mid ha hmid]
    have hat : |a * t| ≤ 2 * r := by
      rw [abs_mul, abs_of_pos ha0]
      have : a * |t| ≤ a * (r / a ^ 2) := mul_le_mul_of_nonneg_left hmid ha0.le
      have e : a * (r / a ^ 2) = r / a := by field_simp
      have : r / a ≤ r := by rw [div_le_iff₀ ha0]; nlinarith
      linarith
    have hfa := hf _ hat
    have hfa0 : 0 ≤ |f (a * t)| := abs_nonneg _
    have e : wholeLineJ1Cutoff m (a * t) * f (a * t) - wholeLineJ1Cutoff m t * (a ^ (-c) * f (a * t)) =
        (wholeLineJ1Cutoff m (a * t) - wholeLineJ1Cutoff m t) * f (a * t) +
          (1 - a ^ (-c)) * wholeLineJ1Cutoff m t * f (a * t) := by ring
    rw [e]
    have h1 : |wholeLineJ1Cutoff m (a * t) - wholeLineJ1Cutoff m t| ≤ (a - 1) * r := by
      refine (wholeLineJ1Cutoff_sub_le m _ _).trans ?_
      rw [show a * t - t = (a - 1) * t by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a - 1)]
      exact mul_le_mul_of_nonneg_left (hmid.trans hs0) (by linarith)
    have h2 : |(1 - a ^ (-c)) * wholeLineJ1Cutoff m t| ≤ 1 - a ^ (-c) := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - a ^ (-c)),
        abs_of_nonneg (hcut t).1]
      exact mul_le_of_le_one_right (by linarith) (hcut t).2
    calc _ ≤ |(wholeLineJ1Cutoff m (a * t) - wholeLineJ1Cutoff m t) * f (a * t)| +
          |(1 - a ^ (-c)) * wholeLineJ1Cutoff m t * f (a * t)| := by
            exact abs_add_le _ _
      _ = |wholeLineJ1Cutoff m (a * t) - wholeLineJ1Cutoff m t| * |f (a * t)| +
          |(1 - a ^ (-c)) * wholeLineJ1Cutoff m t| * |f (a * t)| := by
            rw [abs_mul, abs_mul]
      _ ≤ ((a - 1) * r) * M + (1 - a ^ (-c)) * M := by
            gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ a - 1) hr.le) hM]
  · push Not at hmid
    have hψ1 := abs_dilProfile_le ha hr ht
    have hψ2 := le_abs_dilProfile ha hr hmid.le
    have hat : |a * t| ≤ 2 * r := by
      rw [abs_mul, abs_of_pos ha0]; nlinarith [abs_nonneg t]
    have hfa := hf _ hat
    have hfψ := hf _ (hψ1.trans (by linarith))
    have hd : r - r / a ^ 2 ≤ 3 * (a - 1) * r := by
      have : r - r / a ^ 2 = r * (a - 1) * (a + 1) / a ^ 2 := by field_simp; ring
      rw [this, div_le_iff₀ (by positivity)]
      have h3 : 0 ≤ r * (a - 1) := mul_nonneg hr.le (by linarith)
      nlinarith [mul_nonneg h3 (show (0:ℝ) ≤ a ^ 2 - 1 by nlinarith),
        mul_nonneg h3 (show (0:ℝ) ≤ 3 * a ^ 2 - (a + 1) by nlinarith)]
    have hc1 : wholeLineJ1Cutoff m (dilProfile a r t) ≤ r - r / a ^ 2 :=
      wholeLineJ1Cutoff_le_of_le_abs m hs0 hψ2
    have hc2 : wholeLineJ1Cutoff m t ≤ r - r / a ^ 2 :=
      wholeLineJ1Cutoff_le_of_le_abs m hs0 hmid.le
    have hd0 : 0 ≤ r - r / a ^ 2 := by linarith
    calc _ ≤ |wholeLineJ1Cutoff m (dilProfile a r t) * f (dilProfile a r t)| +
          |wholeLineJ1Cutoff m t * (a ^ (-c) * f (a * t))| := abs_sub _ _
      _ = wholeLineJ1Cutoff m (dilProfile a r t) * |f (dilProfile a r t)| +
          wholeLineJ1Cutoff m t * (a ^ (-c) * |f (a * t)|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hcut _).1, abs_of_nonneg (hcut _).1,
              abs_of_nonneg hac0]
      _ ≤ (r - r / a ^ 2) * M + (r - r / a ^ 2) * (1 * M) := by
            gcongr
      _ ≤ _ := by
            have : (r - r / a ^ 2) * M + (r - r / a ^ 2) * (1 * M) ≤ 6 * (a - 1) * r * M := by
              nlinarith [mul_le_mul_of_nonneg_right hd hM]
            nlinarith

end Value

section Distance

theorem wholeLineLocalJ1Term_le_of_windowDistance (m : ℕ) {f g : WholeLineCadlag} {δ : ℝ}
    (h : wholeLineJ1WindowDistance m f g ≤ δ) :
    wholeLineLocalJ1Term m f g ≤ (1 / 2 : ℝ) ^ (m + 1) * δ := by
  unfold wholeLineLocalJ1Term
  exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans h) (by positivity)

/-- Local J1 distance bound from the window distances of the first `N + 1` windows. -/
theorem dist_wholeLine_le_of_windowDistance {f g : WholeLineCadlag} {δ : ℝ} (N : ℕ)
    (hδ : 0 ≤ δ) (h : ∀ m : ℕ, m ≤ N → wholeLineJ1WindowDistance m f g ≤ δ) :
    dist f g ≤ δ + (1 / 2 : ℝ) ^ (N + 1) := by
  change wholeLineLocalJ1Distance f g ≤ _
  unfold wholeLineLocalJ1Distance
  have hgeo : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) := by
    simpa [Nat.add_comm] using
      (summable_nat_add_iff (f := fun n : ℕ => (1 / 2 : ℝ) ^ n) 1).mpr summable_geometric_two
  have hsum : Summable (fun m => wholeLineLocalJ1Term m f g) :=
    Summable.of_nonneg_of_le (wholeLineLocalJ1Term_nonneg f g) (wholeLineLocalJ1Term_le_geom f g)
      hgeo
  rw [← hsum.sum_add_tsum_nat_add (N + 1)]
  have h1 : ∑ i ∈ Finset.range (N + 1), wholeLineLocalJ1Term i f g ≤ δ := by
    calc _ ≤ ∑ i ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (i + 1) * δ := by
          refine Finset.sum_le_sum fun i hi => wholeLineLocalJ1Term_le_of_windowDistance i ?_
          exact h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      _ = (∑ i ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (i + 1)) * δ := by rw [Finset.sum_mul]
      _ ≤ 1 * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ
          rw [sum_range_half_pow]; have : (0 : ℝ) ≤ (1 / 2) ^ (N + 1) := by positivity
          linarith
      _ = δ := one_mul δ
  have h2 : ∑' i, wholeLineLocalJ1Term (i + (N + 1)) f g ≤ (1 / 2 : ℝ) ^ (N + 1) := by
    calc _ ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (i + 1) := by
          refine Summable.tsum_le_tsum (fun i => ?_) ?_ ?_
          · refine (wholeLineLocalJ1Term_le_geom f g _).trans (le_of_eq ?_)
            ring
          · exact (summable_nat_add_iff (N + 1)).mpr hsum
          · exact hgeo.mul_left _
      _ = (1 / 2 : ℝ) ^ (N + 1) := by
          rw [tsum_mul_left]
          have : ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) = 1 := by
            simp only [pow_succ, tsum_mul_right, tsum_geometric_two]; norm_num
          rw [this, mul_one]
  linarith

/-- Each term of the local J1 distance is at most the distance. -/
theorem wholeLineLocalJ1Term_le_dist (m : ℕ) (f g : WholeLineCadlag) :
    wholeLineLocalJ1Term m f g ≤ dist f g := by
  change _ ≤ wholeLineLocalJ1Distance f g
  have hgeo : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) := by
    simpa [Nat.add_comm] using
      (summable_nat_add_iff (f := fun n : ℕ => (1 / 2 : ℝ) ^ n) 1).mpr summable_geometric_two
  have hsum : Summable (fun m => wholeLineLocalJ1Term m f g) :=
    Summable.of_nonneg_of_le (wholeLineLocalJ1Term_nonneg f g) (wholeLineLocalJ1Term_le_geom f g)
      hgeo
  exact hsum.le_tsum m (fun j _ => wholeLineLocalJ1Term_nonneg f g j)

/-- A small window distance gives an explicit time change with small displacement and value
error. -/
theorem exists_timeChange_of_windowDistance_lt (m : ℕ) (f g : WholeLineCadlag) {η : ℝ}
    (h : wholeLineJ1WindowDistance m f g < η) :
    ∃ φ : J1TimeChange (2 * ((m : ℝ) + 1)),
      (∀ u : J1Window (2 * ((m : ℝ) + 1)), |(φ u : ℝ) - (u : ℝ)| < η) ∧
      (∀ u : J1Window (2 * ((m : ℝ) + 1)),
        |wholeLineJ1Cutoff m ((φ u : ℝ) - ((m : ℝ) + 1)) * f.1 ((φ u : ℝ) - ((m : ℝ) + 1)) -
          wholeLineJ1Cutoff m ((u : ℝ) - ((m : ℝ) + 1)) * g.1 ((u : ℝ) - ((m : ℝ) + 1))| < η) := by
  have : Nonempty (J1TimeChange (2 * ((m : ℝ) + 1))) := ⟨OrderIso.refl _⟩
  unfold wholeLineJ1WindowDistance j1WindowDist at h
  obtain ⟨φ, hφ⟩ := exists_lt_of_ciInf_lt h
  refine ⟨φ, fun u => ?_, fun u => ?_⟩
  · exact lt_of_le_of_lt ((le_ciSup_of_le (j1WindowTimeChangeDistortion_bddAbove φ) u le_rfl).trans
      (le_max_left _ _)) hφ
  · exact lt_of_le_of_lt ((le_ciSup_of_le (j1WindowValueError_bddAbove
      (wholeLineJ1WindowPath m f) (wholeLineJ1WindowPath m g) φ) u le_rfl).trans
      (le_max_right _ _)) hφ

/-- The window distance between a path and its dilation. -/
theorem wholeLineJ1WindowDistance_dilate_le (m : ℕ) (f g : WholeLineCadlag) {a c M : ℝ}
    (ha : 1 ≤ a) (ha2 : a ≤ 2) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hg : ∀ t : ℝ, g.1 t = a ^ (-c) * f.1 (a * t))
    (hf : ∀ s : ℝ, |s| ≤ 2 * ((m : ℝ) + 1) → |f.1 s| ≤ M) :
    wholeLineJ1WindowDistance m f g ≤
      (6 * (a - 1) * ((m : ℝ) + 1) + (1 - a ^ (-c))) * (1 + M) := by
  set r : ℝ := (m : ℝ) + 1 with hr_def
  have hr : 0 < r := by rw [hr_def]; positivity
  have hac1 : a ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by linarith)
  have hε : 0 ≤ 6 * (a - 1) * r + (1 - a ^ (-c)) := by
    have : 0 ≤ 6 * (a - 1) * r := by
      have : 0 ≤ a - 1 := by linarith
      positivity
    linarith
  obtain ⟨φ, hφ⟩ := exists_dilTimeChange ha m
  refine wholeLineJ1WindowDistance_le_of_timeChange m f g φ (by positivity) ?_ ?_
  · intro u
    have hu := u.2
    rw [hφ u]
    have h := abs_dilProfile_sub_le ha hr (t := (u : ℝ) - r) (abs_le.mpr ⟨by linarith [hu.1],
      by linarith [hu.2]⟩)
    rw [show dilProfile a r ((u : ℝ) - r) + r - u = dilProfile a r ((u : ℝ) - r) - ((u : ℝ) - r)
      by ring]
    refine h.trans ?_
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ a - 1) hr.le) hM, hac1,
      mul_nonneg hε hM]
  · intro u
    have hu := u.2
    rw [hφ u, add_sub_cancel_right, hg]
    have h := dilate_value_le m ha ha2 hc hM f.1 hf
      (t := (u : ℝ) - r) (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    refine h.trans ?_
    nlinarith [mul_nonneg hε hM]

/-- The local J1 distance between a path and its dilation, for `|f| ≤ M` on the window
`|s| ≤ 2 (N + 1)`. -/
theorem dist_dilate_le (N : ℕ) (f g : WholeLineCadlag) {a c M : ℝ}
    (ha : 1 ≤ a) (ha2 : a ≤ 2) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hg : ∀ t : ℝ, g.1 t = a ^ (-c) * f.1 (a * t))
    (hf : ∀ s : ℝ, |s| ≤ 2 * ((N : ℝ) + 1) → |f.1 s| ≤ M) :
    dist f g ≤ (6 * (a - 1) * ((N : ℝ) + 1) + (1 - a ^ (-c))) * (1 + M) + (1 / 2 : ℝ) ^ (N + 1) := by
  have hac1 : a ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by linarith)
  have hε : 0 ≤ 6 * (a - 1) * ((N : ℝ) + 1) + (1 - a ^ (-c)) := by
    have : 0 ≤ 6 * (a - 1) * ((N : ℝ) + 1) := by
      have : 0 ≤ a - 1 := by linarith
      positivity
    linarith
  refine dist_wholeLine_le_of_windowDistance N (by positivity) fun m hm => ?_
  refine (wholeLineJ1WindowDistance_dilate_le m f g ha ha2 hc hM hg fun s hs => hf s ?_).trans ?_
  · have : (m : ℝ) ≤ N := by exact_mod_cast hm
    linarith
  · have : (m : ℝ) ≤ N := by exact_mod_cast hm
    have h1 : 6 * (a - 1) * ((m : ℝ) + 1) ≤ 6 * (a - 1) * ((N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

end Distance

end

end

end BipolarUniversality.StableFCLT
