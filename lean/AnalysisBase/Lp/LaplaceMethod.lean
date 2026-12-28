/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Laplace's method for exponential integrals

This file proves the Lemma of Section 4.5.2 (printed p. 217, PDF p. 233) of L. C. Evans,
*Partial Differential Equations*, second edition (`evansPartialDifferentialEquations2010`), giving
the vanishing-parameter asymptotics of Laplace-type weighted averages
`(∫ y, l y * exp (-k y / ε)) / (∫ y, exp (-k y / ε)) → l y₀` as `ε → 0⁺`, where `y₀` is the unique
global minimum point of `k`.

Because the proof relies only on properness of Euclidean space, positivity of Lebesgue measure on
open balls, and integrability of Gaussian majorants, the main theorem is proved in arbitrary
dimension `n : ℕ` on `EuclideanSpace ℝ (Fin n)`, and then specialized directly to `ℝ` so one-
dimensional callers need no `EuclideanSpace ℝ (Fin 1)` boilerplate:

* `AnalysisBase.Lp.integrable_exp_neg_div_of_quadratic_growth`: for continuous `k` growing at least
  quadratically (`c * ‖y‖ ^ 2 - C ≤ k y` with `0 < c`) and every `ε > 0`,
  `fun y => Real.exp (-k y / ε)` is Lebesgue-integrable on `EuclideanSpace ℝ (Fin n)`.
* `AnalysisBase.Lp.integral_exp_neg_div_pos_of_quadratic_growth`: under the same hypotheses,
  `0 < ∫ y, Real.exp (-k y / ε)` for every `ε > 0`, ensuring the denominator is never zero.
* `AnalysisBase.Lp.integrable_mul_exp_neg_div_of_linear_quadratic_growth`: if in addition `l` is
  continuous and grows at most linearly (`|l y| ≤ A * ‖y‖ + B`), then
  `fun y => l y * Real.exp (-k y / ε)` is Lebesgue-integrable for every `ε > 0`.
* `AnalysisBase.Lp.tendsto_laplace_method` (Evans §4.5.2, Lemma, p. 217, on `ℝⁿ`): if furthermore
  `y₀` is the unique global minimum point of `k` (`∀ y, y ≠ y₀ → k y₀ < k y`), the ratio of
  integrals tends to `l y₀` along `𝓝[>] 0`.
* `AnalysisBase.Lp.integrable_exp_neg_div_of_quadratic_growth_real`,
  `AnalysisBase.Lp.integral_exp_neg_div_pos_of_quadratic_growth_real`,
  `AnalysisBase.Lp.integrable_mul_exp_neg_div_of_linear_quadratic_growth_real`, and
  `AnalysisBase.Lp.tendsto_laplace_method_real`: the corresponding one-dimensional statements for
  `k, l : ℝ → ℝ`.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology

namespace AnalysisBase.Lp

/-! ## Gaussian majorants and integrability on `EuclideanSpace ℝ (Fin n)` -/

private theorem integrable_exp_neg_mul_sq_norm {n : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) => Real.exp (-b * ‖y‖ ^ 2)) := by
  have hc : 0 < (b : ℂ).re := by simpa using hb
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin n) hc 0 0
  refine (Complex.reCLM.integrable_comp h).congr (Eventually.of_forall fun y => ?_)
  have hexp : (-(b : ℂ) * (‖y‖ : ℂ) ^ 2 + 0 * inner ℝ (0 : EuclideanSpace ℝ (Fin n)) y) =
      ((-b * ‖y‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  change (Complex.exp _).re = Real.exp (-b * ‖y‖ ^ 2)
  rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_re]

private theorem mul_exp_neg_mul_sq_le {b : ℝ} (hb : 0 < b) (x : ℝ) :
    x * Real.exp (-b * x ^ 2) ≤
      Real.exp (1 / (2 * b)) * Real.exp (-(b / 2) * x ^ 2) := by
  have hsq : x ≤ (b / 2) * x ^ 2 + 1 / (2 * b) := by
    have h0 : 0 ≤ (b / 2) * (x - 1 / b) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have h1 : (b / 2) * (x - 1 / b) ^ 2 = (b / 2) * x ^ 2 - x + 1 / (2 * b) := by
      field_simp
      ring
    linarith
  have hexp : x ≤ Real.exp ((b / 2) * x ^ 2 + 1 / (2 * b)) :=
    hsq.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  calc
    x * Real.exp (-b * x ^ 2)
        ≤ Real.exp ((b / 2) * x ^ 2 + 1 / (2 * b)) * Real.exp (-b * x ^ 2) :=
      mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    _ = Real.exp (1 / (2 * b) + -(b / 2) * x ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ = Real.exp (1 / (2 * b)) * Real.exp (-(b / 2) * x ^ 2) := Real.exp_add _ _

/-- **Denominator integrability in Laplace's method** (Evans, *Partial Differential Equations*,
2nd ed., §4.5.2, Lemma, printed p. 217): if `k : EuclideanSpace ℝ (Fin n) → ℝ` is continuous and
grows at least quadratically (`c * ‖y‖ ^ 2 - C ≤ k y` with `0 < c`), then `y ↦ exp(-k(y) / ε)` is
Lebesgue-integrable on `EuclideanSpace ℝ (Fin n)` for every `ε > 0`. -/
theorem integrable_exp_neg_div_of_quadratic_growth {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) → ℝ} (hk_cont : Continuous k)
    (hk_growth : ∃ c > 0, ∃ C : ℝ, ∀ y, c * ‖y‖ ^ 2 - C ≤ k y) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun y => Real.exp (-k y / ε)) := by
  obtain ⟨c, hc, C, hkC⟩ := hk_growth
  have hmeas : AEStronglyMeasurable (fun y => Real.exp (-k y / ε)) volume :=
    (Real.continuous_exp.comp (hk_cont.neg.div_const ε)).aestronglyMeasurable
  refine ((integrable_exp_neg_mul_sq_norm (div_pos hc hε)).const_mul (Real.exp (C / ε))).mono'
    hmeas (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hk_div : (c * ‖y‖ ^ 2 - C) / ε ≤ k y / ε := div_le_div_of_nonneg_right (hkC y) hε.le
  have hrew : C / ε + -(c / ε) * ‖y‖ ^ 2 = -(c * ‖y‖ ^ 2 - C) / ε := by ring
  have hneg : -(c * ‖y‖ ^ 2 - C) / ε = -((c * ‖y‖ ^ 2 - C) / ε) := neg_div _ _
  have hneg_k : -k y / ε = -(k y / ε) := neg_div _ _
  linarith

/-- **Positivity of the denominator in Laplace's method** (Evans, *Partial Differential Equations*,
2nd ed., §4.5.2, Lemma, printed p. 217): if `k : EuclideanSpace ℝ (Fin n) → ℝ` is continuous and
grows at least quadratically (`c * ‖y‖ ^ 2 - C ≤ k y` with `0 < c`), then
`0 < ∫ y, Real.exp (-k y / ε)` for every `ε > 0`. -/
theorem integral_exp_neg_div_pos_of_quadratic_growth {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) → ℝ} (hk_cont : Continuous k)
    (hk_growth : ∃ c > 0, ∃ C : ℝ, ∀ y, c * ‖y‖ ^ 2 - C ≤ k y) {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ y, Real.exp (-k y / ε) :=
  integral_pos_of_integrable_nonneg_nonzero
    (Real.continuous_exp.comp (hk_cont.neg.div_const ε))
    (integrable_exp_neg_div_of_quadratic_growth hk_cont hk_growth hε)
    (fun _ => (Real.exp_pos _).le)
    (x := 0) (Real.exp_pos _).ne'

/-- **Numerator integrability in Laplace's method** (Evans, *Partial Differential Equations*,
2nd ed., §4.5.2, Lemma, printed p. 217): if `k, l : EuclideanSpace ℝ (Fin n) → ℝ` are continuous,
`l` grows at most linearly (`|l y| ≤ A * ‖y‖ + B`), and `k` grows at least quadratically
(`c * ‖y‖ ^ 2 - C ≤ k y` with `0 < c`), then `y ↦ l(y) * exp(-k(y) / ε)` is Lebesgue-integrable on
`EuclideanSpace ℝ (Fin n)` for every `ε > 0`. -/
theorem integrable_mul_exp_neg_div_of_linear_quadratic_growth {n : ℕ}
    {k l : EuclideanSpace ℝ (Fin n) → ℝ} (hk_cont : Continuous k) (hl_cont : Continuous l)
    (hl_growth : ∃ A B : ℝ, ∀ y, |l y| ≤ A * ‖y‖ + B)
    (hk_growth : ∃ c > 0, ∃ C : ℝ, ∀ y, c * ‖y‖ ^ 2 - C ≤ k y) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun y => l y * Real.exp (-k y / ε)) := by
  obtain ⟨A, B, hlAB⟩ := hl_growth
  obtain ⟨c, hc, C, hkC⟩ := hk_growth
  set b : ℝ := c / ε
  have hb : 0 < b := div_pos hc hε
  set A' : ℝ := max A 0
  have hA' : 0 ≤ A' := le_max_right A 0
  have hB : 0 ≤ B := by
    have h0 := hlAB 0
    simp only [norm_zero, mul_zero, zero_add] at h0
    exact (abs_nonneg _).trans h0
  set K : ℝ := Real.exp (C / ε) * (A' * Real.exp (1 / (2 * b)) + B)
  have hmeas : AEStronglyMeasurable (fun y => l y * Real.exp (-k y / ε)) volume :=
    (hl_cont.mul (Real.continuous_exp.comp (hk_cont.neg.div_const ε))).aestronglyMeasurable
  refine ((integrable_exp_neg_mul_sq_norm (half_pos hb)).const_mul K).mono'
    hmeas (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hl_le : |l y| ≤ A' * ‖y‖ + B := by
    refine (hlAB y).trans ?_
    gcongr
    exact le_max_left A 0
  have hexp_le : Real.exp (-k y / ε) ≤ Real.exp (C / ε) * Real.exp (-b * ‖y‖ ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hk_div : (c * ‖y‖ ^ 2 - C) / ε ≤ k y / ε := div_le_div_of_nonneg_right (hkC y) hε.le
    have hrew : C / ε + -b * ‖y‖ ^ 2 = -(c * ‖y‖ ^ 2 - C) / ε := by
      dsimp [b]
      ring
    have hneg : -(c * ‖y‖ ^ 2 - C) / ε = -((c * ‖y‖ ^ 2 - C) / ε) := neg_div _ _
    have hneg_k : -k y / ε = -(k y / ε) := neg_div _ _
    linarith
  have hlin_gauss : ‖y‖ * Real.exp (-b * ‖y‖ ^ 2) ≤
      Real.exp (1 / (2 * b)) * Real.exp (-(b / 2) * ‖y‖ ^ 2) :=
    mul_exp_neg_mul_sq_le hb ‖y‖
  have hconst_gauss : Real.exp (-b * ‖y‖ ^ 2) ≤ Real.exp (-(b / 2) * ‖y‖ ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (b / 2) * ‖y‖ ^ 2 := mul_nonneg (half_pos hb).le (sq_nonneg _)
    linarith
  calc
    |l y| * Real.exp (-k y / ε)
        ≤ (A' * ‖y‖ + B) * (Real.exp (C / ε) * Real.exp (-b * ‖y‖ ^ 2)) :=
      mul_le_mul hl_le hexp_le (Real.exp_pos _).le (by positivity)
    _ = Real.exp (C / ε) * (A' * (‖y‖ * Real.exp (-b * ‖y‖ ^ 2)) +
          B * Real.exp (-b * ‖y‖ ^ 2)) := by ring
    _ ≤ Real.exp (C / ε) * (A' * (Real.exp (1 / (2 * b)) * Real.exp (-(b / 2) * ‖y‖ ^ 2)) +
          B * Real.exp (-(b / 2) * ‖y‖ ^ 2)) := by
      gcongr
    _ = K * Real.exp (-(b / 2) * ‖y‖ ^ 2) := by
      dsimp [K]
      ring

/-! ## Strict energy gap away from the unique minimizer and Laplace's method -/

private theorem exists_pos_lower_bound_compl_ball {n : ℕ}
    {k : EuclideanSpace ℝ (Fin n) → ℝ} {y₀ : EuclideanSpace ℝ (Fin n)}
    (hk_cont : Continuous k)
    (hk_growth : ∃ c > 0, ∃ C : ℝ, ∀ y, c * ‖y‖ ^ 2 - C ≤ k y)
    (hk_min : ∀ y, y ≠ y₀ → k y₀ < k y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ α > 0, ∀ y ∉ ball y₀ δ, 2 * α ≤ k y - k y₀ := by
  obtain ⟨c, hc, C, hkC⟩ := hk_growth
  set C' : ℝ := C + k y₀
  set R : ℝ := (max C' 0 + 1) / c + 1
  have hR_ge_one : 1 ≤ R := by
    dsimp [R]
    have hnonneg : 0 ≤ (max C' 0 + 1) / c := div_nonneg (by positivity) hc.le
    linarith
  have h_outside : ∀ y : EuclideanSpace ℝ (Fin n), R < ‖y‖ → 1 ≤ k y - k y₀ := by
    intro y hyR
    have hR_sq : R ≤ ‖y‖ ^ 2 := by nlinarith
    have hdiv : (max C' 0 + 1) / c < ‖y‖ ^ 2 := by
      dsimp [R] at hR_sq
      linarith
    have hmul : max C' 0 + 1 < ‖y‖ ^ 2 * c := (div_lt_iff₀ hc).mp hdiv
    have hC' : C' ≤ max C' 0 := le_max_left C' 0
    have hk_y : c * ‖y‖ ^ 2 - C ≤ k y := hkC y
    dsimp [C'] at hC'
    linarith [mul_comm c (‖y‖ ^ 2)]
  set K : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R \ ball y₀ δ
  have hK_compact : IsCompact K := (isCompact_closedBall 0 R).diff isOpen_ball
  by_cases hK : K.Nonempty
  · obtain ⟨y₁, hy₁_mem, hy₁_min⟩ :=
      hK_compact.exists_isMinOn hK (hk_cont.sub continuous_const).continuousOn
    have hy₁_ne : y₁ ≠ y₀ := fun h => hy₁_mem.2 (h ▸ mem_ball_self hδ)
    have hpos₁ : 0 < k y₁ - k y₀ := sub_pos.mpr (hk_min y₁ hy₁_ne)
    refine ⟨min 1 (k y₁ - k y₀) / 2, by positivity, fun y hy => ?_⟩
    by_cases hyR : ‖y‖ ≤ R
    · have hyK : y ∈ K := ⟨mem_closedBall_zero_iff.mpr hyR, hy⟩
      have hle : k y₁ - k y₀ ≤ k y - k y₀ := hy₁_min hyK
      linarith [min_le_right 1 (k y₁ - k y₀)]
    · linarith [h_outside y (lt_of_not_ge hyR), min_le_left 1 (k y₁ - k y₀)]
  · refine ⟨1 / 2, by norm_num, fun y hy => ?_⟩
    have hyR : R < ‖y‖ := by
      by_contra! hle
      exact hK ⟨y, mem_closedBall_zero_iff.mpr hle, hy⟩
    linarith [h_outside y hyR]

/-- **Laplace's method for exponential integral ratios** (Evans, *Partial Differential Equations*,
2nd ed., §4.5.2, Lemma (Asymptotics), printed p. 217): let `k, l : EuclideanSpace ℝ (Fin n) → ℝ` be
continuous functions such that `l` grows at most linearly (`|l y| ≤ A * ‖y‖ + B`), `k` grows at
least quadratically (`c * ‖y‖ ^ 2 - C ≤ k y` with `0 < c`), and `y₀` is the unique global minimum
point of `k` (`∀ y, y ≠ y₀ → k y₀ < k y`). Then as `ε → 0⁺` (`𝓝[>] 0`),
`(∫ y, l y * Real.exp (-k y / ε)) / (∫ y, Real.exp (-k y / ε)) → l y₀`.

Compared with Evans's one-dimensional statement:
1. The domain is generalized from `ℝ` to `EuclideanSpace ℝ (Fin n)` for arbitrary `n : ℕ` because
   properness of closed balls, positivity of Lebesgue measure on open balls, and Gaussian
   integrability hold uniformly in all dimensions; `tendsto_laplace_method_real` specializes back to
   `ℝ`.
2. Evans writes `lim_{ε → 0}`, where `ε > 0` is the viscosity parameter from (20)–(21) on p. 216;
   for `ε < 0`, `exp(-k(y) / ε)` grows super-exponentially and is not integrable, so the limit is
   taken along `𝓝[>] 0`.
3. Under these hypotheses, both integrands are Lebesgue-integrable and the denominator is strictly
   positive for every `ε > 0` (`integrable_mul_exp_neg_div_of_linear_quadratic_growth`,
   `integrable_exp_neg_div_of_quadratic_growth`, `integral_exp_neg_div_pos_of_quadratic_growth`). -/
theorem tendsto_laplace_method {n : ℕ}
    {k l : EuclideanSpace ℝ (Fin n) → ℝ} {y₀ : EuclideanSpace ℝ (Fin n)}
    (hk_cont : Continuous k) (hl_cont : Continuous l)
    (hl_growth : ∃ A B : ℝ, ∀ y, |l y| ≤ A * ‖y‖ + B)
    (hk_growth : ∃ c > 0, ∃ C : ℝ, ∀ y, c * ‖y‖ ^ 2 - C ≤ k y)
    (hk_min : ∀ y, y ≠ y₀ → k y₀ < k y) :
    Tendsto
      (fun ε : ℝ =>
        (∫ y, l y * Real.exp (-k y / ε)) / ∫ y, Real.exp (-k y / ε))
      (𝓝[>] 0) (𝓝 (l y₀)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ, hδ_l⟩ :=
    Metric.continuousAt_iff.mp (hl_cont.continuousAt (x := y₀)) (η / 2) (half_pos hη)
  obtain ⟨α, hα, hα_gap⟩ := exists_pos_lower_bound_compl_ball hk_cont hk_growth hk_min hδ
  obtain ⟨r, hr, hr_k⟩ :=
    Metric.continuousAt_iff.mp (hk_cont.continuousAt (x := y₀)) α hα
  set k₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => k y - k y₀
  have hk₀_cont : Continuous k₀ := hk_cont.sub continuous_const
  have hk₀_growth : ∃ c > 0, ∃ C : ℝ, ∀ y, c * ‖y‖ ^ 2 - C ≤ k₀ y := by
    obtain ⟨c, hc, C, hkC⟩ := hk_growth
    exact ⟨c, hc, C + k y₀, fun y => by dsimp [k₀]; linarith [hkC y]⟩
  have hl₀_cont : Continuous (fun y => |l y - l y₀|) := (hl_cont.sub continuous_const).abs
  have hl₀_growth : ∃ A B : ℝ, ∀ y, |(|l y - l y₀|)| ≤ A * ‖y‖ + B := by
    obtain ⟨A, B, hlAB⟩ := hl_growth
    refine ⟨A, B + |l y₀|, fun y => ?_⟩
    rw [abs_abs]
    linarith [abs_sub (l y) (l y₀), hlAB y]
  set G : EuclideanSpace ℝ (Fin n) → ℝ := fun y => |l y - l y₀| * Real.exp (-k₀ y / 4)
  have hG_int : Integrable G :=
    integrable_mul_exp_neg_div_of_linear_quadratic_growth hk₀_cont hl₀_cont hl₀_growth hk₀_growth
      (by norm_num : (0 : ℝ) < 4)
  have hG_nonneg : ∀ y, 0 ≤ G y := fun y => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  set vr : ℝ := volume.real (ball y₀ r)
  have hvr_pos : 0 < vr :=
    ENNReal.toReal_pos (measure_ball_pos volume y₀ hr).ne' measure_ball_lt_top.ne
  have h_tail_tendsto :
      Tendsto (fun ε : ℝ => ((∫ y, G y) / vr) * Real.exp (-α / (2 * ε))) (𝓝[>] 0) (𝓝 0) := by
    have h_inv : Tendsto (fun ε : ℝ => (α / 2) * ε⁻¹) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (half_pos hα) tendsto_inv_nhdsGT_zero
    have h_exp : Tendsto (fun ε : ℝ => Real.exp (-α / (2 * ε))) (𝓝[>] 0) (𝓝 0) := by
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h_inv).congr fun ε => ?_
      dsimp only [Function.comp_apply]
      congr 1
      ring
    simpa only [mul_zero] using h_exp.const_mul ((∫ y, G y) / vr)
  have h_ev_small :
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ((∫ y, G y) / vr) * Real.exp (-α / (2 * ε)) < η / 2 :=
    (tendsto_order.mp h_tail_tendsto).2 (η / 2) (half_pos hη)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, h_ev_small] with ε hε_Ioo hε_tail
  obtain ⟨hε, hε_lt_one⟩ := hε_Ioo
  have hε_le_one : ε ≤ 1 := hε_lt_one.le
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun y => Real.exp (-k₀ y / ε)
  have hf_int : Integrable f :=
    integrable_exp_neg_div_of_quadratic_growth hk₀_cont hk₀_growth hε
  have hf_nonneg : ∀ y, 0 ≤ f y := fun _ => (Real.exp_pos _).le
  have hZ_pos : 0 < ∫ y, f y :=
    integral_exp_neg_div_pos_of_quadratic_growth hk₀_cont hk₀_growth hε
  have hlf_int : Integrable (fun y => l y * f y) :=
    integrable_mul_exp_neg_div_of_linear_quadratic_growth hk₀_cont hl_cont hl_growth hk₀_growth hε
  have habs_int : Integrable (fun y => |l y - l y₀| * f y) :=
    integrable_mul_exp_neg_div_of_linear_quadratic_growth hk₀_cont hl₀_cont hl₀_growth hk₀_growth hε
  have h_ratio_shift :
      (∫ y, l y * Real.exp (-k y / ε)) / (∫ y, Real.exp (-k y / ε)) =
        (∫ y, l y * f y) / ∫ y, f y := by
    have h_den :
        (fun y => Real.exp (-k y / ε)) = fun y => Real.exp (-k y₀ / ε) * f y := by
      funext y
      dsimp [f, k₀]
      rw [← Real.exp_add]
      congr 1
      ring
    have h_num :
        (fun y => l y * Real.exp (-k y / ε)) =
          fun y => Real.exp (-k y₀ / ε) * (l y * f y) := by
      funext y
      rw [congr_fun h_den y]
      ring
    rw [h_num, h_den, integral_const_mul, integral_const_mul,
      mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have h_diff_eq :
      (∫ y, l y * f y) / (∫ y, f y) - l y₀ =
        (∫ y, (l y - l y₀) * f y) / ∫ y, f y := by
    have hsub : (fun y => (l y - l y₀) * f y) = fun y => l y * f y - l y₀ * f y := by
      funext y
      ring
    rw [hsub, integral_sub hlf_int (hf_int.const_mul (l y₀)), integral_const_mul, sub_div,
      mul_div_cancel_right₀ _ hZ_pos.ne']
  have h_dist_le :
      dist ((∫ y, l y * Real.exp (-k y / ε)) / ∫ y, Real.exp (-k y / ε)) (l y₀) ≤
        (∫ y, |l y - l y₀| * f y) / ∫ y, f y := by
    rw [Real.dist_eq, h_ratio_shift, h_diff_eq, abs_div, abs_of_pos hZ_pos]
    gcongr
    calc
      |∫ y, (l y - l y₀) * f y|
          = ‖∫ y, (l y - l y₀) * f y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖(l y - l y₀) * f y‖ := norm_integral_le_integral_norm _
      _ = ∫ y, |l y - l y₀| * f y := by
        congr 1 with y
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nonneg y)]
  have h_near :
      ∫ y in ball y₀ δ, |l y - l y₀| * f y ≤ (η / 2) * ∫ y, f y := by
    have h1 :
        ∫ y in ball y₀ δ, |l y - l y₀| * f y ≤ ∫ y in ball y₀ δ, (η / 2) * f y := by
      refine setIntegral_mono_on habs_int.integrableOn (hf_int.const_mul (η / 2)).integrableOn
        isOpen_ball.measurableSet fun y hy => ?_
      have hly : |l y - l y₀| ≤ η / 2 := (Real.dist_eq (l y) (l y₀) ▸ hδ_l hy).le
      exact mul_le_mul_of_nonneg_right hly (hf_nonneg y)
    have h2 : ∫ y in ball y₀ δ, (η / 2) * f y = (η / 2) * ∫ y in ball y₀ δ, f y :=
      integral_const_mul _ _
    have h3 : ∫ y in ball y₀ δ, f y ≤ ∫ y, f y :=
      setIntegral_le_integral hf_int (Eventually.of_forall hf_nonneg)
    exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 (half_pos hη).le))
  have h_far :
      ∫ y in (ball y₀ δ)ᶜ, |l y - l y₀| * f y ≤
        Real.exp (-3 * α / (2 * ε)) * ∫ y, G y := by
    have h1 :
        ∫ y in (ball y₀ δ)ᶜ, |l y - l y₀| * f y ≤
          ∫ y in (ball y₀ δ)ᶜ, Real.exp (-3 * α / (2 * ε)) * G y := by
      refine setIntegral_mono_on habs_int.integrableOn
        (hG_int.const_mul (Real.exp (-3 * α / (2 * ε)))).integrableOn
        isOpen_ball.measurableSet.compl fun y hy => ?_
      dsimp only [G, f]
      rw [mul_left_comm (Real.exp (-3 * α / (2 * ε))), ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply Real.exp_le_exp.mpr
      have hk₀_gap : 2 * α ≤ k₀ y := hα_gap y hy
      have hk₀_pos : 0 ≤ k₀ y := by linarith
      have h_quarter : k₀ y / 4 ≤ k₀ y / (4 * ε) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity)]
        nlinarith
      have h_three_quarters : 3 * α / (2 * ε) ≤ 3 * k₀ y / (4 * ε) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h_split : -k₀ y / ε = -(3 * k₀ y / (4 * ε)) + -(k₀ y / (4 * ε)) := by
        field_simp
        ring
      have h_rhs : -3 * α / (2 * ε) + -k₀ y / 4 = -(3 * α / (2 * ε)) + -(k₀ y / 4) := by ring
      linarith
    have h2 :
        ∫ y in (ball y₀ δ)ᶜ, Real.exp (-3 * α / (2 * ε)) * G y =
          Real.exp (-3 * α / (2 * ε)) * ∫ y in (ball y₀ δ)ᶜ, G y :=
      integral_const_mul _ _
    have h3 : ∫ y in (ball y₀ δ)ᶜ, G y ≤ ∫ y, G y :=
      setIntegral_le_integral hG_int (Eventually.of_forall hG_nonneg)
    exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le))
  have h_den_lower : vr * Real.exp (-α / ε) ≤ ∫ y, f y := by
    have h_const_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => Real.exp (-α / ε))
        (ball y₀ r) :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have h1 :
        ∫ _ in ball y₀ r, Real.exp (-α / ε) ≤ ∫ y in ball y₀ r, f y := by
      refine setIntegral_mono_on h_const_int hf_int.integrableOn isOpen_ball.measurableSet
        fun y hy => ?_
      apply Real.exp_le_exp.mpr
      have hk_le : k₀ y ≤ α := by
        have hlt : |k y - k y₀| < α := Real.dist_eq (k y) (k y₀) ▸ hr_k hy
        dsimp [k₀]
        exact (le_abs_self _).trans hlt.le
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hk_le hε.le
    have h2 : ∫ _ in ball y₀ r, Real.exp (-α / ε) = vr * Real.exp (-α / ε) := by
      simp [vr]
    have h3 : ∫ y in ball y₀ r, f y ≤ ∫ y, f y :=
      setIntegral_le_integral hf_int (Eventually.of_forall hf_nonneg)
    linarith
  have h_split_num :
      ∫ y, |l y - l y₀| * f y =
        (∫ y in ball y₀ δ, |l y - l y₀| * f y) + ∫ y in (ball y₀ δ)ᶜ, |l y - l y₀| * f y :=
    (integral_add_compl isOpen_ball.measurableSet habs_int).symm
  have h_far_div :
      (Real.exp (-3 * α / (2 * ε)) * ∫ y, G y) / (∫ y, f y) ≤
        ((∫ y, G y) / vr) * Real.exp (-α / (2 * ε)) := by
    have hG_int_nonneg : 0 ≤ ∫ y, G y := integral_nonneg hG_nonneg
    have h_num_nonneg : 0 ≤ Real.exp (-3 * α / (2 * ε)) * ∫ y, G y :=
      mul_nonneg (Real.exp_pos _).le hG_int_nonneg
    have h_den_pos' : 0 < vr * Real.exp (-α / ε) := mul_pos hvr_pos (Real.exp_pos _)
    calc
      (Real.exp (-3 * α / (2 * ε)) * ∫ y, G y) / (∫ y, f y)
          ≤ (Real.exp (-3 * α / (2 * ε)) * ∫ y, G y) / (vr * Real.exp (-α / ε)) :=
        div_le_div_of_nonneg_left h_num_nonneg h_den_pos' h_den_lower
      _ = ((∫ y, G y) / vr) * (Real.exp (-3 * α / (2 * ε)) / Real.exp (-α / ε)) := by ring
      _ = ((∫ y, G y) / vr) * Real.exp (-α / (2 * ε)) := by
        rw [← Real.exp_sub]
        congr 2
        field_simp
        ring
  calc
    dist ((∫ y, l y * Real.exp (-k y / ε)) / ∫ y, Real.exp (-k y / ε)) (l y₀)
        ≤ (∫ y, |l y - l y₀| * f y) / ∫ y, f y := h_dist_le
    _ = (∫ y in ball y₀ δ, |l y - l y₀| * f y) / (∫ y, f y) +
          (∫ y in (ball y₀ δ)ᶜ, |l y - l y₀| * f y) / ∫ y, f y := by
      rw [h_split_num, add_div]
    _ ≤ ((η / 2) * ∫ y, f y) / (∫ y, f y) +
          (Real.exp (-3 * α / (2 * ε)) * ∫ y, G y) / ∫ y, f y := by
      gcongr
    _ = η / 2 + (Real.exp (-3 * α / (2 * ε)) * ∫ y, G y) / ∫ y, f y := by
      rw [mul_div_cancel_right₀ _ hZ_pos.ne']
    _ ≤ η / 2 + ((∫ y, G y) / vr) * Real.exp (-α / (2 * ε)) := by
      linarith [h_far_div]
    _ < η / 2 + η / 2 := by linarith
    _ = η := add_halves η

/-! ## One-dimensional specialization on `ℝ` -/

private def euc1ToReal : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private theorem measurePreserving_euc1ToReal : MeasurePreserving euc1ToReal volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

private theorem continuous_euc1ToReal : Continuous euc1ToReal :=
  (continuous_apply (0 : Fin 1)).comp (PiLp.continuous_ofLp 2 fun _ : Fin 1 => ℝ)

private theorem abs_euc1ToReal (x : EuclideanSpace ℝ (Fin 1)) : |euc1ToReal x| = ‖x‖ := by
  simp [euc1ToReal, PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs]

private theorem sq_euc1ToReal (x : EuclideanSpace ℝ (Fin 1)) : (euc1ToReal x) ^ 2 = ‖x‖ ^ 2 := by
  rw [← sq_abs, abs_euc1ToReal]

/-- **One-dimensional denominator integrability in Laplace's method** (Evans, *Partial Differential
Equations*, 2nd ed., §4.5.2, Lemma, printed p. 217): if `k : ℝ → ℝ` is continuous and grows at
least quadratically (`c * y ^ 2 - C ≤ k y` with `0 < c`), then `y ↦ exp(-k(y) / ε)` is
Lebesgue-integrable on `ℝ` for every `ε > 0`. -/
theorem integrable_exp_neg_div_of_quadratic_growth_real {k : ℝ → ℝ} (hk_cont : Continuous k)
    (hk_growth : ∃ c > 0, ∃ C : ℝ, ∀ y : ℝ, c * y ^ 2 - C ≤ k y) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun y : ℝ => Real.exp (-k y / ε)) := by
  rw [← measurePreserving_euc1ToReal.integrable_comp_emb euc1ToReal.measurableEmbedding]
  refine integrable_exp_neg_div_of_quadratic_growth (hk_cont.comp continuous_euc1ToReal) ?_ hε
  obtain ⟨c, hc, C, hkC⟩ := hk_growth
  refine ⟨c, hc, C, fun x => ?_⟩
  rw [Function.comp_apply, ← sq_euc1ToReal]
  exact hkC (euc1ToReal x)

/-- **One-dimensional positivity of the denominator in Laplace's method** (Evans, *Partial
Differential Equations*, 2nd ed., §4.5.2, Lemma, printed p. 217): if `k : ℝ → ℝ` is continuous and
grows at least quadratically (`c * y ^ 2 - C ≤ k y` with `0 < c`), then
`0 < ∫ y : ℝ, Real.exp (-k y / ε)` for every `ε > 0`. -/
theorem integral_exp_neg_div_pos_of_quadratic_growth_real {k : ℝ → ℝ} (hk_cont : Continuous k)
    (hk_growth : ∃ c > 0, ∃ C : ℝ, ∀ y : ℝ, c * y ^ 2 - C ≤ k y) {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ y : ℝ, Real.exp (-k y / ε) := by
  rw [← measurePreserving_euc1ToReal.integral_comp']
  refine integral_exp_neg_div_pos_of_quadratic_growth (hk_cont.comp continuous_euc1ToReal) ?_ hε
  obtain ⟨c, hc, C, hkC⟩ := hk_growth
  refine ⟨c, hc, C, fun x => ?_⟩
  rw [Function.comp_apply, ← sq_euc1ToReal]
  exact hkC (euc1ToReal x)

/-- **One-dimensional numerator integrability in Laplace's method** (Evans, *Partial Differential
Equations*, 2nd ed., §4.5.2, Lemma, printed p. 217): if `k, l : ℝ → ℝ` are continuous, `l` grows
at most linearly (`|l y| ≤ A * |y| + B`), and `k` grows at least quadratically
(`c * y ^ 2 - C ≤ k y` with `0 < c`), then `y ↦ l(y) * exp(-k(y) / ε)` is Lebesgue-integrable on
`ℝ` for every `ε > 0`. -/
theorem integrable_mul_exp_neg_div_of_linear_quadratic_growth_real {k l : ℝ → ℝ}
    (hk_cont : Continuous k) (hl_cont : Continuous l)
    (hl_growth : ∃ A B : ℝ, ∀ y : ℝ, |l y| ≤ A * |y| + B)
    (hk_growth : ∃ c > 0, ∃ C : ℝ, ∀ y : ℝ, c * y ^ 2 - C ≤ k y) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun y : ℝ => l y * Real.exp (-k y / ε)) := by
  rw [← measurePreserving_euc1ToReal.integrable_comp_emb euc1ToReal.measurableEmbedding]
  refine integrable_mul_exp_neg_div_of_linear_quadratic_growth
    (hk_cont.comp continuous_euc1ToReal) (hl_cont.comp continuous_euc1ToReal) ?_ ?_ hε
  · obtain ⟨A, B, hlAB⟩ := hl_growth
    refine ⟨A, B, fun x => ?_⟩
    rw [Function.comp_apply, ← abs_euc1ToReal]
    exact hlAB (euc1ToReal x)
  · obtain ⟨c, hc, C, hkC⟩ := hk_growth
    refine ⟨c, hc, C, fun x => ?_⟩
    rw [Function.comp_apply, ← sq_euc1ToReal]
    exact hkC (euc1ToReal x)

/-- **One-dimensional Laplace's method** (Evans, *Partial Differential Equations*, 2nd ed., §4.5.2,
Lemma (Asymptotics), printed p. 217): let `k, l : ℝ → ℝ` be continuous functions such that `l`
grows at most linearly (`|l y| ≤ A * |y| + B`), `k` grows at least quadratically
(`c * y ^ 2 - C ≤ k y` with `0 < c`), and `y₀ ∈ ℝ` is the unique global minimum point of `k`
(`∀ y : ℝ, y ≠ y₀ → k y₀ < k y`). Then as `ε → 0⁺` (`𝓝[>] 0`),
`(∫ y : ℝ, l y * Real.exp (-k y / ε)) / (∫ y : ℝ, Real.exp (-k y / ε)) → l y₀`. -/
theorem tendsto_laplace_method_real {k l : ℝ → ℝ} {y₀ : ℝ}
    (hk_cont : Continuous k) (hl_cont : Continuous l)
    (hl_growth : ∃ A B : ℝ, ∀ y : ℝ, |l y| ≤ A * |y| + B)
    (hk_growth : ∃ c > 0, ∃ C : ℝ, ∀ y : ℝ, c * y ^ 2 - C ≤ k y)
    (hk_min : ∀ y : ℝ, y ≠ y₀ → k y₀ < k y) :
    Tendsto
      (fun ε : ℝ =>
        (∫ y : ℝ, l y * Real.exp (-k y / ε)) / ∫ y : ℝ, Real.exp (-k y / ε))
      (𝓝[>] 0) (𝓝 (l y₀)) := by
  set x₀ : EuclideanSpace ℝ (Fin 1) := euc1ToReal.symm y₀
  have hx₀ : euc1ToReal x₀ = y₀ := euc1ToReal.apply_symm_apply y₀
  have h := tendsto_laplace_method (y₀ := x₀)
    (hk_cont.comp continuous_euc1ToReal) (hl_cont.comp continuous_euc1ToReal)
    (by
      obtain ⟨A, B, hlAB⟩ := hl_growth
      refine ⟨A, B, fun x => ?_⟩
      rw [Function.comp_apply, ← abs_euc1ToReal]
      exact hlAB (euc1ToReal x))
    (by
      obtain ⟨c, hc, C, hkC⟩ := hk_growth
      refine ⟨c, hc, C, fun x => ?_⟩
      rw [Function.comp_apply, ← sq_euc1ToReal]
      exact hkC (euc1ToReal x))
    (fun x hx => by
      have hx_ne : euc1ToReal x ≠ y₀ := by
        intro heq
        apply hx
        exact euc1ToReal.injective (heq.trans hx₀.symm)
      simpa only [Function.comp_apply, hx₀] using hk_min (euc1ToReal x) hx_ne)
  rw [Function.comp_apply, hx₀] at h
  refine h.congr fun ε => ?_
  have hnum := measurePreserving_euc1ToReal.integral_comp'
    (fun y : ℝ => l y * Real.exp (-k y / ε))
  have hden := measurePreserving_euc1ToReal.integral_comp'
    (fun y : ℝ => Real.exp (-k y / ε))
  dsimp only [Function.comp_apply] at hnum hden ⊢
  rw [hnum, hden]

end AnalysisBase.Lp
