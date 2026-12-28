/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Local `L¹` bounds for convex functions

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 6.7(ii), first inequality (p. 267): there is `C`, depending only on `n`, such that every
convex `f : ℝⁿ → ℝ` satisfies `sup_{B(x, r/2)} |f| ≤ C ⨍_{B(x, r)} |f| dy` for every ball `B(x, r)`.

The book proves this for `f ∈ C²` through the gradient inequality and then approximates; the
proof here is elementary and works for every convex `f` (which is continuous, hence locally
integrable): the upper bound uses the reflection `u ↦ 2 y - u` of a ball about its center, and
the lower bound the inequality `f(z) ≥ 2 f(w) - f(2 w - z)` at a point `w` where `|f|` is at most
its average. The supremum is stated pointwise. Only the first inequality is proved here, not the
bound on the gradient.
-/

namespace AnalysisBase.Convex

open MeasureTheory Metric Set
open scoped Topology

variable {n : ℕ}

/-- A convex function at the center of a ball is at most its average over the ball. -/
private lemma convex_mul_real_le_setIntegral {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) (hc : Continuous f) (y : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    f y * volume.real (closedBall y s) ≤ ∫ u in closedBall y s, f u := by
  set B := closedBall y s with hB
  have hint : IntegrableOn f B := hc.continuousOn.integrableOn_compact (isCompact_closedBall y s)
  have hint2 : IntegrableOn (fun u => f ((2 : ℝ) • y - u)) B :=
    (hc.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall y s)
  have hR : ∫ u in B, f ((2 : ℝ) • y - u) = ∫ u in B, f u := by
    rw [← integral_indicator measurableSet_closedBall,
      ← integral_indicator measurableSet_closedBall]
    have h := integral_sub_left_eq_self (B.indicator f) volume ((2 : ℝ) • y)
    rw [← h]
    congr 1
    ext u
    by_cases hu : u ∈ B
    · have : (2 : ℝ) • y - u ∈ B := by
        rw [hB, mem_closedBall] at hu ⊢
        have : (2 : ℝ) • y - u - y = -(u - y) := by module
        rw [dist_eq_norm, this, norm_neg, ← dist_eq_norm]; exact hu
      rw [indicator_of_mem hu, indicator_of_mem this]
    · have : (2 : ℝ) • y - u ∉ B := by
        rw [hB, mem_closedBall] at hu ⊢
        have : (2 : ℝ) • y - u - y = -(u - y) := by module
        rw [dist_eq_norm, this, norm_neg, ← dist_eq_norm]; exact hu
      rw [indicator_of_notMem hu, indicator_of_notMem this]
  have hpt : ∀ u, 2 * f y ≤ f u + f ((2 : ℝ) • y - u) := by
    intro u
    have := hf.2 (mem_univ u) (mem_univ ((2 : ℝ) • y - u)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have e : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • ((2 : ℝ) • y - u) = y := by module
    rw [e] at this
    simp only [smul_eq_mul] at this
    linarith
  have h1 : ∫ u in B, 2 * f y ≤ ∫ u in B, (f u + f ((2 : ℝ) • y - u)) :=
    setIntegral_mono_on (integrableOn_const (by simp [hB, measure_closedBall_lt_top.ne]))
      (hint.add hint2) measurableSet_closedBall fun u _ => hpt u
  rw [integral_add hint hint2, hR, setIntegral_const, smul_eq_mul] at h1
  linarith

/-- The volume of a closed ball of radius `s ≥ 0` is `sⁿ` times that of the unit ball. -/
private lemma real_volume_closedBall (y : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (closedBall y s) = s ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [Measure.addHaar_real_closedBall volume y hs, finrank_euclideanSpace_fin]

private lemma real_volume_ball_one_pos :
    0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

/-- If `B(y, s) ⊆ B(x, r)`, then `f(y) sⁿ ≤ rⁿ ⨍_{B(x, r)} |f|` for convex continuous `f`. -/
private lemma convex_mul_pow_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ univ f)
    (hc : Continuous f) {x y : EuclideanSpace ℝ (Fin n)} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hsub : closedBall y s ⊆ closedBall x r) :
    f y * s ^ n ≤ r ^ n * ⨍ u in closedBall x r, |f u| := by
  have hc1 := real_volume_ball_one_pos (n := n)
  have hint : ∀ z t, IntegrableOn (fun u => |f u|) (closedBall z t) := fun z t =>
    (hc.abs).continuousOn.integrableOn_compact (isCompact_closedBall z t)
  have hV : volume.real (closedBall x r) ≠ 0 := by
    rw [real_volume_closedBall x hr.le]; positivity
  have h1 := convex_mul_real_le_setIntegral hf hc y s
  have h2 : ∫ u in closedBall y s, f u ≤ ∫ u in closedBall y s, |f u| :=
    setIntegral_mono_on ((hc.continuousOn).integrableOn_compact (isCompact_closedBall y s))
      (hint y s) measurableSet_closedBall fun u _ => le_abs_self _
  have h3 : ∫ u in closedBall y s, |f u| ≤ ∫ u in closedBall x r, |f u| :=
    setIntegral_mono_set (hint x r) (ae_of_all _ fun u => abs_nonneg _)
      (ae_of_all _ hsub)
  have h4 : ∫ u in closedBall x r, |f u| = volume.real (closedBall x r) *
      ⨍ u in closedBall x r, |f u| := by
    rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hV, one_mul]
  rw [real_volume_closedBall y hs.le] at h1
  rw [h4, real_volume_closedBall x hr.le] at h3
  have h5 : f y * (s ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ≤
      r ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ⨍ u in closedBall x r, |f u| := by linarith
  have h6 : (f y * s ^ n) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
      (r ^ n * ⨍ u in closedBall x r, |f u|) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by linarith
  exact le_of_mul_le_mul_right h6 hc1

/-- If `B(z, ρ) ⊆ B(x, r)`, some `w ∈ B(z, ρ)` has `|f(w)| ρⁿ ≤ rⁿ ⨍_{B(x, r)} |f|`. -/
private lemma exists_abs_mul_pow_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hc : Continuous f)
    {x z : EuclideanSpace ℝ (Fin n)} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hsub : closedBall z ρ ⊆ closedBall x r) :
    ∃ w ∈ closedBall z ρ, |f w| * ρ ^ n ≤ r ^ n * ⨍ u in closedBall x r, |f u| := by
  have hc1 := real_volume_ball_one_pos (n := n)
  have hint : ∀ z t, IntegrableOn (fun u => |f u|) (closedBall z t) := fun z t =>
    (hc.abs).continuousOn.integrableOn_compact (isCompact_closedBall z t)
  have hV : volume.real (closedBall x r) ≠ 0 := by
    rw [real_volume_closedBall x hr.le]; positivity
  have hVz : 0 < volume.real (closedBall z ρ) := by
    rw [real_volume_closedBall z hρ.le]; positivity
  obtain ⟨w, hw, hwle⟩ := exists_le_setAverage (μ := volume) (s := closedBall z ρ)
    (f := fun u => |f u|) (measure_closedBall_pos volume z hρ).ne' measure_closedBall_lt_top.ne
    (hint z ρ)
  refine ⟨w, hw, ?_⟩
  have h3 : ∫ u in closedBall z ρ, |f u| ≤ ∫ u in closedBall x r, |f u| :=
    setIntegral_mono_set (hint x r) (ae_of_all _ fun u => abs_nonneg _)
      (ae_of_all _ hsub)
  have h4 : ∫ u in closedBall x r, |f u| = volume.real (closedBall x r) *
      ⨍ u in closedBall x r, |f u| := by
    rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hV, one_mul]
  rw [setAverage_eq, smul_eq_mul] at hwle
  have h5 : |f w| * volume.real (closedBall z ρ) ≤ ∫ u in closedBall z ρ, |f u| := by
    have := (le_inv_mul_iff₀ hVz).1 hwle
    rwa [mul_comm] at this
  rw [h4, real_volume_closedBall x hr.le] at h3
  rw [real_volume_closedBall z hρ.le] at h5
  have h6 : (|f w| * ρ ^ n) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
      (r ^ n * ⨍ u in closedBall x r, |f u|) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by linarith
  exact le_of_mul_le_mul_right h6 hc1

/-- **Local bound for convex functions** (Evans–Gariepy, Theorem 6.7(ii), first inequality,
p. 267). There is a constant `C`, depending only on `n`, such that for every convex
`f : ℝⁿ → ℝ`, every ball `B(x, r)` and every `z ∈ B(x, r/2)`,
`|f z| ≤ C ⨍_{B(x, r)} |f| dy`; that is, `sup_{B(x, r/2)} |f| ≤ C ⨍_{B(x, r)} |f| dy`. -/
theorem exists_const_abs_le_average_of_convexOn (n : ℕ) :
    ∃ C : ℝ, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ConvexOn ℝ univ f →
      ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
        ∀ z ∈ closedBall x (r / 2), |f z| ≤ C * ⨍ y in closedBall x r, |f y| := by
  refine ⟨3 * 8 ^ n, fun f hf x r hr z hz => ?_⟩
  have hc : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  set M := ⨍ u in closedBall x r, |f u| with hM
  have hM0 : 0 ≤ M := average_nonneg (fun u => abs_nonneg _)
  have hz' := mem_closedBall.1 hz
  have hr2 : (0 : ℝ) < r / 2 := by positivity
  have hr8 : (0 : ℝ) < r / 8 := by positivity
  have hr4 : (0 : ℝ) < r / 4 := by positivity
  have p2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have p4 : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have p8 : (0 : ℝ) < (8 : ℝ) ^ n := by positivity
  have hrn : (0 : ℝ) < r ^ n := by positivity
  -- upper bound
  have hup : f z ≤ 2 ^ n * M := by
    have h := convex_mul_pow_le hf hc hr hr2 (y := z) (x := x) (by
      intro u hu
      rw [mem_closedBall] at hu ⊢
      calc dist u x ≤ dist u z + dist z x := dist_triangle _ _ _
        _ ≤ r / 2 + r / 2 := add_le_add hu hz'
        _ = r := by ring)
    have e : (r / 2) ^ n = r ^ n / 2 ^ n := by rw [div_pow]
    rw [e] at h
    have h' : f z * (r ^ n / 2 ^ n) * 2 ^ n ≤ r ^ n * M * 2 ^ n :=
      mul_le_mul_of_nonneg_right h p2.le
    rw [mul_assoc, div_mul_cancel₀ _ p2.ne'] at h'
    have : f z * r ^ n ≤ (2 ^ n * M) * r ^ n := by linarith
    exact le_of_mul_le_mul_right this hrn
  -- lower bound
  obtain ⟨w, hw, hwle⟩ := exists_abs_mul_pow_le hc (x := x) (z := z) hr hr8 (by
    intro u hu
    rw [mem_closedBall] at hu ⊢
    calc dist u x ≤ dist u z + dist z x := dist_triangle _ _ _
      _ ≤ r / 8 + r / 2 := add_le_add hu hz'
      _ ≤ r := by linarith)
  have hw' := mem_closedBall.1 hw
  have hwM : |f w| ≤ 8 ^ n * M := by
    have e : (r / 8) ^ n = r ^ n / 8 ^ n := by rw [div_pow]
    rw [e] at hwle
    have h' := mul_le_mul_of_nonneg_right hwle p8.le
    rw [mul_assoc, div_mul_cancel₀ _ p8.ne'] at h'
    have : |f w| * r ^ n ≤ (8 ^ n * M) * r ^ n := by linarith
    exact le_of_mul_le_mul_right this hrn
  set y : EuclideanSpace ℝ (Fin n) := (2 : ℝ) • w - z with hy
  have hfy : f y ≤ 4 ^ n * M := by
    have h := convex_mul_pow_le hf hc hr hr4 (y := y) (x := x) (by
      intro u hu
      rw [mem_closedBall] at hu ⊢
      have h1 : dist y x ≤ 3 * r / 4 := by
        have e : y - x = (z - x) + (2 : ℝ) • (w - z) := by rw [hy]; module
        rw [dist_eq_norm, e]
        calc ‖(z - x) + (2 : ℝ) • (w - z)‖ ≤ ‖z - x‖ + ‖(2 : ℝ) • (w - z)‖ := norm_add_le _ _
          _ = dist z x + 2 * dist w z := by
            rw [norm_smul, Real.norm_two, dist_eq_norm, dist_eq_norm]
          _ ≤ r / 2 + 2 * (r / 8) := by gcongr
          _ = 3 * r / 4 := by ring
      calc dist u x ≤ dist u y + dist y x := dist_triangle _ _ _
        _ ≤ r / 4 + 3 * r / 4 := add_le_add hu h1
        _ = r := by ring)
    have e : (r / 4) ^ n = r ^ n / 4 ^ n := by rw [div_pow]
    rw [e] at h
    have h' := mul_le_mul_of_nonneg_right h p4.le
    rw [mul_assoc, div_mul_cancel₀ _ p4.ne'] at h'
    have : f y * r ^ n ≤ (4 ^ n * M) * r ^ n := by nlinarith
    exact le_of_mul_le_mul_right this hrn
  have hconv : f w ≤ (1 / 2) * f z + (1 / 2) * f y := by
    have := hf.2 (mem_univ z) (mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have e : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • y = w := by rw [hy]; module
    rw [e] at this
    simpa only [smul_eq_mul] using this
  have hlow : -(2 * 8 ^ n * M + 4 ^ n * M) ≤ f z := by
    have := neg_abs_le (f w)
    nlinarith
  have h2 : (2 : ℝ) ^ n ≤ 8 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h4 : (4 : ℝ) ^ n ≤ 8 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right h2 hM0, mul_le_mul_of_nonneg_right h4 hM0]

end AnalysisBase.Convex
