/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoFormulaApproxLimit

/-! # Convergence lemmas for the limit step of the general Itô formula

Øksendal, *Stochastic Differential Equations*, proof of Theorem 4.2.1. As in the one-dimensional
case (Theorem 4.1.2, see `ItoFormulaApproxLimit`), the general Itô formula is first proved for
approximating processes and then passed to the limit. This file proves the deterministic
convergence lemmas of that limit step: on a path, the `ds`-integrands
`a + ∑_i b_i U_i + ½ ∑_{i,j} c_ij ∑_l V_il V_jl` converge in `L¹`, the `dB_l`-integrands
`∑_i b_i V_il` converge in `L²`, and in `EuclideanSpace ℝ (Fin n)` convergence in measure follows
from that of the coordinates.

## Main results

* `AnalysisBase.Stochastic.tendsto_lintegral_enorm_mul_sub_mul`: if `∫ (V_i - v)² → 0`,
  `∫ (W_i - w)² → 0`, `∫ v² < ∞` and `∫ w² < ∞`, then `∫ |V_i W_i - v w| → 0`.
* `AnalysisBase.Stochastic.tendsto_lintegral_enorm_mul_sub_of_tendsto`: if `c_i` are bounded by
  `D` and converge almost everywhere to `c`, `∫ |F_i - f| → 0` and `∫ |f| < ∞`, then
  `∫ |c_i F_i - c f| → 0`.
* `AnalysisBase.Stochastic.tendsto_integral_drift_multidim_of_tendsto`: the convergence of the
  `ds`-integrals `∫ (a_k + ∑_i b_ki U_ki + ½ ∑_{i,j} c_kij ∑_l V_kil V_kjl)` for bounded
  coefficients converging almost everywhere.
* `AnalysisBase.Stochastic.tendsto_lintegral_sq_sum_mul_sub`: `∫ (∑_i b_ki V_ki - ∑_i b_i v_i)² → 0`
  for bounded coefficients converging almost everywhere.
* `AnalysisBase.Stochastic.tendstoInMeasure_euclidean_of_forall_coord`: in
  `EuclideanSpace ℝ (Fin n)`, convergence in measure follows from the convergence in measure of
  each coordinate.

## Method

The products `V_i W_i` are reduced to squares by polarization,
`4 V W = (V + W)² - (V - W)²`, and the squares are handled by
`tendsto_lintegral_enorm_sq_sub_sq`. A bounded coefficient converging almost everywhere is handled
by dominated convergence, as in `ItoFormulaApproxLimit`. -/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### Products of `L²`-convergent factors -/

/-- `ofReal (z²) ≤ 2 ofReal (x²) + 2 ofReal (y²)` when `z² ≤ 2 x² + 2 y²`. -/
private lemma ofReal_sq_le_two_mul_add {x y z : ℝ} (h : z ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2) :
    ENNReal.ofReal (z ^ 2) ≤ 2 * ENNReal.ofReal (x ^ 2) + 2 * ENNReal.ofReal (y ^ 2) := by
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

/-- If `(Z_i - z)² ≤ 2 (V_i - v)² + 2 (W_i - w)²` pointwise, `∫ (V_i - v)² → 0` and
`∫ (W_i - w)² → 0`, then `∫ (Z_i - z)² → 0`. -/
private lemma tendsto_lintegral_sq_sub_of_le {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {Z V W : ℕ → α → ℝ} {z v w : α → ℝ} (hVm : ∀ i, Measurable (V i))
    (hWm : ∀ i, Measurable (W i)) (hvm : Measurable v) (hwm : Measurable w)
    (hle : ∀ i s, (Z i s - z s) ^ 2 ≤ 2 * (V i s - v s) ^ 2 + 2 * (W i s - w s) ^ 2)
    (hV : Tendsto (fun i ↦ ∫⁻ s, ENNReal.ofReal ((V i s - v s) ^ 2) ∂μ) atTop (𝓝 0))
    (hW : Tendsto (fun i ↦ ∫⁻ s, ENNReal.ofReal ((W i s - w s) ^ 2) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun i ↦ ∫⁻ s, ENNReal.ofReal ((Z i s - z s) ^ 2) ∂μ) atTop (𝓝 0) := by
  have hsum := (ENNReal.Tendsto.const_mul (a := 2) hV (Or.inr ENNReal.ofNat_ne_top)).add
    (ENNReal.Tendsto.const_mul (a := 2) hW (Or.inr ENNReal.ofNat_ne_top))
  simp only [mul_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun i ↦ ?_
  calc ∫⁻ s, ENNReal.ofReal ((Z i s - z s) ^ 2) ∂μ
      ≤ ∫⁻ s, (2 * ENNReal.ofReal ((V i s - v s) ^ 2) +
          2 * ENNReal.ofReal ((W i s - w s) ^ 2)) ∂μ :=
        lintegral_mono fun s ↦ ofReal_sq_le_two_mul_add (hle i s)
    _ = _ := by
        have := hVm i; have := hWm i
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop)]

/-- If `z² ≤ 2 v² + 2 w²` pointwise, `∫ v² < ∞` and `∫ w² < ∞`, then `∫ z² < ∞`. -/
private lemma lintegral_ofReal_sq_lt_top_of_le {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {z v w : α → ℝ} (hvm : Measurable v) (hwm : Measurable w)
    (hle : ∀ s, z s ^ 2 ≤ 2 * v s ^ 2 + 2 * w s ^ 2)
    (hv : ∫⁻ s, ENNReal.ofReal (v s ^ 2) ∂μ < ∞) (hw : ∫⁻ s, ENNReal.ofReal (w s ^ 2) ∂μ < ∞) :
    ∫⁻ s, ENNReal.ofReal (z s ^ 2) ∂μ < ∞ := by
  calc ∫⁻ s, ENNReal.ofReal (z s ^ 2) ∂μ
      ≤ ∫⁻ s, (2 * ENNReal.ofReal (v s ^ 2) + 2 * ENNReal.ofReal (w s ^ 2)) ∂μ :=
        lintegral_mono fun s ↦ ofReal_sq_le_two_mul_add (hle s)
    _ = 2 * ∫⁻ s, ENNReal.ofReal (v s ^ 2) ∂μ + 2 * ∫⁻ s, ENNReal.ofReal (w s ^ 2) ∂μ := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop)]
    _ < ∞ := (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hv.ne,
        ENNReal.mul_ne_top ENNReal.ofNat_ne_top hw.ne⟩).lt_top

/-- `|V W - v w| ≤ |(V + W)² - (v + w)²| + |(V - W)² - (v - w)²|`, by polarization. -/
private lemma enorm_mul_sub_mul_le (V W v w : ℝ) :
    ‖V * W - v * w‖ₑ ≤ ‖(V + W) ^ 2 - (v + w) ^ 2‖ₑ + ‖(V - W) ^ 2 - (v - w) ^ 2‖ₑ := by
  have h : |V * W - v * w| ≤ |(V + W) ^ 2 - (v + w) ^ 2| + |(V - W) ^ 2 - (v - w) ^ 2| := by
    have e : V * W - v * w =
        (((V + W) ^ 2 - (v + w) ^ 2) - ((V - W) ^ 2 - (v - w) ^ 2)) / 4 := by ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have := abs_sub ((V + W) ^ 2 - (v + w) ^ 2) ((V - W) ^ 2 - (v - w) ^ 2)
    have h1 := abs_nonneg ((V + W) ^ 2 - (v + w) ^ 2)
    have h2 := abs_nonneg ((V - W) ^ 2 - (v - w) ^ 2)
    linarith
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
    ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

/-- **Products of `L²`-convergent factors converge in `L¹`**: if `∫ (V_i - v)² → 0`,
`∫ (W_i - w)² → 0`, `∫ v² < ∞` and `∫ w² < ∞`, then `∫ |V_i W_i - v w| → 0`. The proof is by
polarization, `4 V W = (V + W)² - (V - W)²`, and `tendsto_lintegral_enorm_sq_sub_sq`. -/
theorem tendsto_lintegral_enorm_mul_sub_mul {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {V W : ℕ → α → ℝ} {v w : α → ℝ} (hVm : ∀ i, Measurable (V i)) (hWm : ∀ i, Measurable (W i))
    (hvm : Measurable v) (hwm : Measurable w)
    (hV : Tendsto (fun i ↦ ∫⁻ s, ENNReal.ofReal ((V i s - v s) ^ 2) ∂μ) atTop (𝓝 0))
    (hW : Tendsto (fun i ↦ ∫⁻ s, ENNReal.ofReal ((W i s - w s) ^ 2) ∂μ) atTop (𝓝 0))
    (hv : ∫⁻ s, ENNReal.ofReal (v s ^ 2) ∂μ < ∞) (hw : ∫⁻ s, ENNReal.ofReal (w s ^ 2) ∂μ < ∞) :
    Tendsto (fun i ↦ ∫⁻ s, ‖V i s * W i s - v s * w s‖ₑ ∂μ) atTop (𝓝 0) := by
  have hP : Tendsto (fun i ↦ ∫⁻ s, ‖(V i s + W i s) ^ 2 - (v s + w s) ^ 2‖ₑ ∂μ) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun i ↦ ∫⁻ s, ENNReal.ofReal ((V i s + W i s - (v s + w s)) ^ 2) ∂μ)
        atTop (𝓝 0) :=
      tendsto_lintegral_sq_sub_of_le hVm hWm hvm hwm
        (fun i s ↦ by nlinarith [sq_nonneg (V i s - v s - (W i s - w s))]) hV hW
    have h2 : ∫⁻ s, ENNReal.ofReal ((v s + w s) ^ 2) ∂μ < ∞ :=
      lintegral_ofReal_sq_lt_top_of_le hvm hwm (fun s ↦ by nlinarith [sq_nonneg (v s - w s)])
        hv hw
    exact tendsto_lintegral_enorm_sq_sub_sq (V := fun i s ↦ V i s + W i s)
      (v := fun s ↦ v s + w s) (fun i ↦ (hVm i).add (hWm i)) (hvm.add hwm) h1 h2
  have hM : Tendsto (fun i ↦ ∫⁻ s, ‖(V i s - W i s) ^ 2 - (v s - w s) ^ 2‖ₑ ∂μ) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun i ↦ ∫⁻ s, ENNReal.ofReal ((V i s - W i s - (v s - w s)) ^ 2) ∂μ)
        atTop (𝓝 0) :=
      tendsto_lintegral_sq_sub_of_le hVm hWm hvm hwm
        (fun i s ↦ by nlinarith [sq_nonneg (V i s - v s + (W i s - w s))]) hV hW
    have h2 : ∫⁻ s, ENNReal.ofReal ((v s - w s) ^ 2) ∂μ < ∞ :=
      lintegral_ofReal_sq_lt_top_of_le hvm hwm (fun s ↦ by nlinarith [sq_nonneg (v s + w s)])
        hv hw
    exact tendsto_lintegral_enorm_sq_sub_sq (V := fun i s ↦ V i s - W i s)
      (v := fun s ↦ v s - w s) (fun i ↦ (hVm i).sub (hWm i)) (hvm.sub hwm) h1 h2
  have hsum := hP.add hM
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun i ↦ ?_
  calc ∫⁻ s, ‖V i s * W i s - v s * w s‖ₑ ∂μ
      ≤ ∫⁻ s, (‖(V i s + W i s) ^ 2 - (v s + w s) ^ 2‖ₑ +
          ‖(V i s - W i s) ^ 2 - (v s - w s) ^ 2‖ₑ) ∂μ :=
        lintegral_mono fun s ↦ enorm_mul_sub_mul_le _ _ _ _
    _ = _ := by
        have := hVm i; have := hWm i
        rw [lintegral_add_left (by fun_prop)]

/-- `∫ |v w| < ∞` when `∫ v² < ∞` and `∫ w² < ∞`, since `|v w| ≤ v² + w²`. -/
private lemma lintegral_enorm_mul_lt_top {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {v w : α → ℝ} (hvm : Measurable v)
    (hv : ∫⁻ s, ENNReal.ofReal (v s ^ 2) ∂μ < ∞) (hw : ∫⁻ s, ENNReal.ofReal (w s ^ 2) ∂μ < ∞) :
    ∫⁻ s, ‖v s * w s‖ₑ ∂μ < ∞ := by
  calc ∫⁻ s, ‖v s * w s‖ₑ ∂μ
      ≤ ∫⁻ s, (ENNReal.ofReal (v s ^ 2) + ENNReal.ofReal (w s ^ 2)) ∂μ := by
        refine lintegral_mono fun s ↦ ?_
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_mul]
        nlinarith [sq_nonneg (|v s| - |w s|), sq_abs (v s), sq_abs (w s), abs_nonneg (v s),
          abs_nonneg (w s)]
    _ = ∫⁻ s, ENNReal.ofReal (v s ^ 2) ∂μ + ∫⁻ s, ENNReal.ofReal (w s ^ 2) ∂μ :=
        lintegral_add_left (by fun_prop) _
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hv, hw⟩

/-! ### A bounded coefficient times an `L¹`-convergent factor -/

/-- **A bounded coefficient times an `L¹`-convergent factor**: if `c_i` are bounded by `D` and
converge almost everywhere to `c`, `∫ |F_i - f| → 0` and `∫ |f| < ∞`, then
`∫ |c_i F_i - c f| → 0`. -/
theorem tendsto_lintegral_enorm_mul_sub_of_tendsto {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {c F : ℕ → α → ℝ} {c' f : α → ℝ} {D : ℝ}
    (hcm : ∀ i, Measurable (c i)) (hFm : ∀ i, Measurable (F i)) (hcm' : Measurable c')
    (hfm : Measurable f) (hbd : ∀ᵐ s ∂μ, ∀ i, |c i s| ≤ D)
    (hlim : ∀ᵐ s ∂μ, Tendsto (fun i ↦ c i s) atTop (𝓝 (c' s)))
    (hF : Tendsto (fun i ↦ ∫⁻ s, ‖F i s - f s‖ₑ ∂μ) atTop (𝓝 0)) (hf : ∫⁻ s, ‖f s‖ₑ ∂μ < ∞) :
    Tendsto (fun i ↦ ∫⁻ s, ‖c i s * F i s - c' s * f s‖ₑ ∂μ) atTop (𝓝 0) := by
  -- the limit obeys the same bound
  have hbd' : ∀ᵐ s ∂μ, |c' s| ≤ D := by
    filter_upwards [hbd, hlim] with s hs hl
    exact le_of_tendsto' (continuous_abs.continuousAt.tendsto.comp hl) hs
  -- `∫ |c_i - c| |f| → 0`, by dominated convergence
  have h2 : Tendsto (fun i ↦ ∫⁻ s, ENNReal.ofReal (|c i s - c' s| * |f s|) ∂μ) atTop
      (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := μ) (f := fun _ ↦ 0)
      (F := fun i s ↦ ENNReal.ofReal (|c i s - c' s| * |f s|))
      (fun s ↦ ENNReal.ofReal (2 * D) * ‖f s‖ₑ)
      (fun i ↦ by have := hcm i; fun_prop) ?_ ?_ ?_
    · simpa using h
    · intro i
      filter_upwards [hbd, hbd'] with s hs hs'
      have hD : 0 ≤ 2 * D := by linarith [abs_nonneg (c i s), hs i]
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hD]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      exact (abs_sub (c i s) (c' s)).trans (by linarith [hs i])
    · rw [lintegral_const_mul _ (by fun_prop)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne
    · filter_upwards [hlim] with s hs
      have h1 : Tendsto (fun i ↦ |c i s - c' s| * |f s|) atTop (𝓝 (|c' s - c' s| * |f s|)) :=
        ((hs.sub_const _).abs).mul_const _
      rw [sub_self, abs_zero, zero_mul] at h1
      have h3 := (ENNReal.continuous_ofReal.tendsto _).comp h1
      rw [ENNReal.ofReal_zero] at h3
      exact h3
  have hsum := (ENNReal.Tendsto.const_mul hF (Or.inr (ENNReal.ofReal_ne_top (r := D)))).add h2
  simp only [mul_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun i ↦ ?_
  calc _ ≤ ∫⁻ s, (ENNReal.ofReal D * ‖F i s - f s‖ₑ +
        ENNReal.ofReal (|c i s - c' s| * |f s|)) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hbd] with s hs
        have hD : 0 ≤ D := (abs_nonneg _).trans (hs i)
        simp only [Real.enorm_eq_ofReal_abs]
        rw [← ENNReal.ofReal_mul hD,
          ← ENNReal.ofReal_add (mul_nonneg hD (abs_nonneg _)) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e : c i s * F i s - c' s * f s = c i s * (F i s - f s) + (c i s - c' s) * f s := by
          ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have := mul_le_mul_of_nonneg_right (hs i) (abs_nonneg (F i s - f s))
        linarith
    _ = _ := by
        have := hFm i
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop)]

/-! ### The `ds`-integrals of the general Itô formula -/

/-- The pointwise bound behind the convergence of the `n`-dimensional `ds`-integrals: the
difference of `a + ∑_i b_i U_i + ½ ∑_{i,j} c_ij ∑_l V_il V_jl` and the same expression in primed
and lower-case letters is at most the sum of the differences of the terms. -/
private lemma enorm_drift_multidim_sub_le {n m : ℕ} (a a' : ℝ) (b U b' u : Fin n → ℝ)
    (c c' : Fin n → Fin n → ℝ) (V v : Fin n → Fin m → ℝ) :
    ‖a + ∑ i, b i * U i + (∑ i, ∑ j, c i j * ∑ l, V i l * V j l) / 2 -
        (a' + ∑ i, b' i * u i + (∑ i, ∑ j, c' i j * ∑ l, v i l * v j l) / 2)‖ₑ ≤
      ‖a - a'‖ₑ + ∑ i, ‖b i * U i - b' i * u i‖ₑ +
        ∑ i, ∑ j, ∑ l, ‖c i j * (V i l * V j l) - c' i j * (v i l * v j l)‖ₑ := by
  have e : a + ∑ i, b i * U i + (∑ i, ∑ j, c i j * ∑ l, V i l * V j l) / 2 -
        (a' + ∑ i, b' i * u i + (∑ i, ∑ j, c' i j * ∑ l, v i l * v j l) / 2) =
      (a - a') + ∑ i, (b i * U i - b' i * u i) +
        (∑ i, ∑ j, ∑ l, (c i j * (V i l * V j l) - c' i j * (v i l * v j l))) / 2 := by
    simp only [Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  have half : ∀ x : ℝ, ‖x / 2‖ₑ ≤ ‖x‖ₑ := fun x ↦ by
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_div, abs_two]
    exact ENNReal.ofReal_le_ofReal (by linarith [abs_nonneg x])
  rw [e]
  refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans
    (add_le_add le_rfl (enorm_sum_le _ _))) ((half _).trans ?_))
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  exact enorm_sum_le _ _

/-- **Convergence of the `n`-dimensional `ds`-integrals** (Øksendal, proof of Theorem 4.2.1): on
a finite measure space, let `a_k, b_ki, c_kij` be bounded by `D` and converge almost everywhere to
`a, b_i, c_ij`, let `∫ |U_ki - u_i| → 0` and `∫ (V_kil - v_il)² → 0`, with `∫ |u_i| < ∞` and
`∫ v_il² < ∞`, and let `a + ∑_i b_i u_i + ½ ∑_{i,j} c_ij ∑_l v_il v_jl` be integrable. Then
`∫ (a_k + ∑_i b_ki U_ki + ½ ∑_{i,j} c_kij ∑_l V_kil V_kjl)` converges to
`∫ (a + ∑_i b_i u_i + ½ ∑_{i,j} c_ij ∑_l v_il v_jl)`. -/
theorem tendsto_integral_drift_multidim_of_tendsto {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] {n m : ℕ} {a : ℕ → α → ℝ} {b U : ℕ → Fin n → α → ℝ}
    {c : ℕ → Fin n → Fin n → α → ℝ} {V : ℕ → Fin n → Fin m → α → ℝ} {a' : α → ℝ}
    {b' u : Fin n → α → ℝ} {c' : Fin n → Fin n → α → ℝ} {v : Fin n → Fin m → α → ℝ} {D : ℝ}
    (ham : ∀ k, Measurable (a k)) (hbm : ∀ k i, Measurable (b k i))
    (hcm : ∀ k i j, Measurable (c k i j)) (hUm : ∀ k i, Measurable (U k i))
    (hVm : ∀ k i l, Measurable (V k i l)) (ham' : Measurable a') (hbm' : ∀ i, Measurable (b' i))
    (hcm' : ∀ i j, Measurable (c' i j)) (hum : ∀ i, Measurable (u i))
    (hvm : ∀ i l, Measurable (v i l))
    (hbd : ∀ᵐ s ∂μ, ∀ k, |a k s| ≤ D ∧ (∀ i, |b k i s| ≤ D) ∧ ∀ i j, |c k i j s| ≤ D)
    (hlim : ∀ᵐ s ∂μ, Tendsto (fun k ↦ a k s) atTop (𝓝 (a' s)) ∧
      (∀ i, Tendsto (fun k ↦ b k i s) atTop (𝓝 (b' i s))) ∧
      ∀ i j, Tendsto (fun k ↦ c k i j s) atTop (𝓝 (c' i j s)))
    (hU : ∀ i, Tendsto (fun k ↦ ∫⁻ s, ‖U k i s - u i s‖ₑ ∂μ) atTop (𝓝 0))
    (hV : ∀ i l, Tendsto (fun k ↦ ∫⁻ s, ENNReal.ofReal ((V k i l s - v i l s) ^ 2) ∂μ) atTop
      (𝓝 0))
    (hu : ∀ i, ∫⁻ s, ‖u i s‖ₑ ∂μ < ∞) (hv : ∀ i l, ∫⁻ s, ENNReal.ofReal (v i l s ^ 2) ∂μ < ∞)
    (hf : Integrable (fun s ↦ a' s + ∑ i, b' i s * u i s +
      (∑ i, ∑ j, c' i j s * ∑ l, v i l s * v j l s) / 2) μ) :
    Tendsto (fun k ↦ ∫ s, (a k s + ∑ i, b k i s * U k i s +
        (∑ i, ∑ j, c k i j s * ∑ l, V k i l s * V k j l s) / 2) ∂μ) atTop
      (𝓝 (∫ s, (a' s + ∑ i, b' i s * u i s +
        (∑ i, ∑ j, c' i j s * ∑ l, v i l s * v j l s) / 2) ∂μ)) := by
  -- each term converges in `L¹`
  have hA : Tendsto (fun k ↦ ∫⁻ s, ‖a k s - a' s‖ₑ ∂μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_enorm_mul_sub_of_tendsto (μ := μ) (c := a)
      (F := fun _ _ ↦ 1) (f := fun _ ↦ 1) ham (fun _ ↦ measurable_const) ham' measurable_const
      (hbd.mono fun s hs k ↦ (hs k).1) (hlim.mono fun s hs ↦ hs.1) (by simp)
      (by simp [measure_lt_top])
    simpa only [mul_one] using h
  have hB : ∀ i, Tendsto (fun k ↦ ∫⁻ s, ‖b k i s * U k i s - b' i s * u i s‖ₑ ∂μ) atTop
      (𝓝 0) := fun i ↦
    tendsto_lintegral_enorm_mul_sub_of_tendsto (c := fun k ↦ b k i) (F := fun k ↦ U k i)
      (fun k ↦ hbm k i) (fun k ↦ hUm k i) (hbm' i) (hum i)
      (hbd.mono fun s hs k ↦ (hs k).2.1 i) (hlim.mono fun s hs ↦ hs.2.1 i) (hU i) (hu i)
  have hC : ∀ i j l, Tendsto (fun k ↦ ∫⁻ s, ‖c k i j s * (V k i l s * V k j l s) -
      c' i j s * (v i l s * v j l s)‖ₑ ∂μ) atTop (𝓝 0) := fun i j l ↦
    tendsto_lintegral_enorm_mul_sub_of_tendsto (c := fun k ↦ c k i j)
      (F := fun k s ↦ V k i l s * V k j l s) (f := fun s ↦ v i l s * v j l s)
      (fun k ↦ hcm k i j) (fun k ↦ (hVm k i l).mul (hVm k j l)) (hcm' i j)
      ((hvm i l).mul (hvm j l)) (hbd.mono fun s hs k ↦ (hs k).2.2 i j)
      (hlim.mono fun s hs ↦ hs.2.2 i j)
      (tendsto_lintegral_enorm_mul_sub_mul (fun k ↦ hVm k i l) (fun k ↦ hVm k j l) (hvm i l)
        (hvm j l) (hV i l) (hV j l) (hv i l) (hv j l))
      (lintegral_enorm_mul_lt_top (hvm i l) (hv i l) (hv j l))
  -- the integrands converge in `L¹`
  have hmA : ∀ k, Measurable fun s ↦ ‖a k s - a' s‖ₑ := fun k ↦ ((ham k).sub ham').enorm
  have hmB : ∀ k i, Measurable fun s ↦ ‖b k i s * U k i s - b' i s * u i s‖ₑ := fun k i ↦
    (((hbm k i).mul (hUm k i)).sub ((hbm' i).mul (hum i))).enorm
  have hmC : ∀ k i j l, Measurable fun s ↦ ‖c k i j s * (V k i l s * V k j l s) -
      c' i j s * (v i l s * v j l s)‖ₑ := fun k i j l ↦
    (((hcm k i j).mul ((hVm k i l).mul (hVm k j l))).sub
      ((hcm' i j).mul ((hvm i l).mul (hvm j l)))).enorm
  have hsum := (hA.add (tendsto_finsetSum Finset.univ fun i _ ↦ hB i)).add
    (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_finsetSum Finset.univ fun l _ ↦ hC i j l)
  simp only [Finset.sum_const_zero, add_zero] at hsum
  have hL1 : Tendsto (fun k ↦ ∫⁻ s, ‖a k s + ∑ i, b k i s * U k i s +
      (∑ i, ∑ j, c k i j s * ∑ l, V k i l s * V k j l s) / 2 -
      (a' s + ∑ i, b' i s * u i s +
        (∑ i, ∑ j, c' i j s * ∑ l, v i l s * v j l s) / 2)‖ₑ ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) fun k ↦ ?_
    calc _ ≤ ∫⁻ s, (‖a k s - a' s‖ₑ + ∑ i, ‖b k i s * U k i s - b' i s * u i s‖ₑ +
          ∑ i, ∑ j, ∑ l, ‖c k i j s * (V k i l s * V k j l s) -
            c' i j s * (v i l s * v j l s)‖ₑ) ∂μ :=
          lintegral_mono fun s ↦ enorm_drift_multidim_sub_le (a k s) (a' s) (fun i ↦ b k i s)
            (fun i ↦ U k i s) (fun i ↦ b' i s) (fun i ↦ u i s) (fun i j ↦ c k i j s)
            (fun i j ↦ c' i j s) (fun i l ↦ V k i l s) (fun i l ↦ v i l s)
      _ = _ := by
          rw [lintegral_add_left
              (by exact (hmA k).add (Finset.measurable_sum _ fun i _ ↦ hmB k i)),
            lintegral_add_left (hmA k), lintegral_finsetSum _ fun i _ ↦ hmB k i,
            lintegral_finsetSum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
              Finset.measurable_sum _ fun l _ ↦ hmC k i j l]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [lintegral_finsetSum _ fun j _ ↦ Finset.measurable_sum _ fun l _ ↦ hmC k i j l]
          exact Finset.sum_congr rfl fun j _ ↦ lintegral_finsetSum _ fun l _ ↦ hmC k i j l
  -- the integrands are eventually integrable, and the integrals converge
  have hmG : ∀ k, Measurable fun s ↦ a k s + ∑ i, b k i s * U k i s +
      (∑ i, ∑ j, c k i j s * ∑ l, V k i l s * V k j l s) / 2 := fun k ↦
    ((ham k).add (Finset.measurable_sum _ fun i _ ↦ (hbm k i).mul (hUm k i))).add
      ((Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        (hcm k i j).mul (Finset.measurable_sum _ fun l _ ↦
          (hVm k i l).mul (hVm k j l))).div_const 2)
  have hmg : Measurable fun s ↦ a' s + ∑ i, b' i s * u i s +
      (∑ i, ∑ j, c' i j s * ∑ l, v i l s * v j l s) / 2 :=
    (ham'.add (Finset.measurable_sum _ fun i _ ↦ (hbm' i).mul (hum i))).add
      ((Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        (hcm' i j).mul (Finset.measurable_sum _ fun l _ ↦
          (hvm i l).mul (hvm j l))).div_const 2)
  refine tendsto_integral_of_L1 _ hf.aestronglyMeasurable ?_ hL1
  filter_upwards [hL1.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))] with k hk
  have hd : Integrable (fun s ↦ a k s + ∑ i, b k i s * U k i s +
      (∑ i, ∑ j, c k i j s * ∑ l, V k i l s * V k j l s) / 2 -
      (a' s + ∑ i, b' i s * u i s + (∑ i, ∑ j, c' i j s * ∑ l, v i l s * v j l s) / 2)) μ :=
    ⟨((hmG k).sub hmg).aestronglyMeasurable, hk.trans ENNReal.one_lt_top⟩
  refine (hd.add hf).congr (Eventually.of_forall fun s ↦ ?_)
  simp

/-! ### Finite sums of `dB`-integrands -/

/-- **Convergence of finite sums of `dB`-integrands in `L²`**: if `b_ki` are bounded by `D` and
converge almost everywhere to `b_i`, `∫ (V_ki - v_i)² → 0` and `∫ v_i² < ∞` for each `i` in a
finite type, then `∫ (∑_i b_ki V_ki - ∑_i b_i v_i)² → 0`. -/
theorem tendsto_lintegral_sq_sum_mul_sub {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {ι : Type*} [Fintype ι] {b V : ℕ → ι → α → ℝ} {b' v : ι → α → ℝ} {D : ℝ}
    (hbm : ∀ k i, Measurable (b k i)) (hVm : ∀ k i, Measurable (V k i))
    (hbm' : ∀ i, Measurable (b' i)) (hvm : ∀ i, Measurable (v i))
    (hbd : ∀ᵐ s ∂μ, ∀ k i, |b k i s| ≤ D)
    (hlim : ∀ᵐ s ∂μ, ∀ i, Tendsto (fun k ↦ b k i s) atTop (𝓝 (b' i s)))
    (hV : ∀ i, Tendsto (fun k ↦ ∫⁻ s, ENNReal.ofReal ((V k i s - v i s) ^ 2) ∂μ) atTop (𝓝 0))
    (hv : ∀ i, ∫⁻ s, ENNReal.ofReal (v i s ^ 2) ∂μ < ∞) :
    Tendsto (fun k ↦ ∫⁻ s, ENNReal.ofReal ((∑ i, b k i s * V k i s - ∑ i, b' i s * v i s) ^ 2)
      ∂μ) atTop (𝓝 0) := by
  have hi : ∀ i, Tendsto (fun k ↦ ∫⁻ s, ENNReal.ofReal ((b k i s * V k i s - b' i s * v i s) ^ 2)
      ∂μ) atTop (𝓝 0) := fun i ↦
    tendsto_lintegral_sq_mul_sub (b := fun k ↦ b k i) (V := fun k ↦ V k i) (fun k ↦ hbm k i)
      (fun k ↦ hVm k i) (hbm' i) (hvm i) (hbd.mono fun s hs k ↦ hs k i)
      (hlim.mono fun s hs ↦ hs i) (hV i) (hv i)
  have hsum := ENNReal.Tendsto.const_mul (tendsto_finsetSum Finset.univ fun i _ ↦ hi i)
    (Or.inr (ENNReal.natCast_ne_top (Fintype.card ι)))
  simp only [Finset.sum_const_zero, mul_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun k ↦ ?_
  calc ∫⁻ s, ENNReal.ofReal ((∑ i, b k i s * V k i s - ∑ i, b' i s * v i s) ^ 2) ∂μ
      ≤ ∫⁻ s, (Fintype.card ι : ℝ≥0∞) *
          ∑ i, ENNReal.ofReal ((b k i s * V k i s - b' i s * v i s) ^ 2) ∂μ := by
        refine lintegral_mono fun s ↦ ?_
        have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun i ↦ b k i s * V k i s - b' i s * v i s)
        rw [Finset.card_univ] at h
        rw [← Finset.sum_sub_distrib, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sq_nonneg _),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal h
    _ = (Fintype.card ι : ℝ≥0∞) *
          ∑ i, ∫⁻ s, ENNReal.ofReal ((b k i s * V k i s - b' i s * v i s) ^ 2) ∂μ := by
        have hm : ∀ i, Measurable fun s ↦
            ENNReal.ofReal ((b k i s * V k i s - b' i s * v i s) ^ 2) := fun i ↦ by
          have := hbm k i; have := hVm k i; have := hbm' i; have := hvm i
          fun_prop
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ ↦ hm i),
          lintegral_finsetSum _ fun i _ ↦ hm i]

/-! ### Convergence in measure of vectors -/

/-- In `EuclideanSpace ℝ (Fin n)`, the distance is at most the sum of the distances of the
coordinates. -/
private lemma dist_le_sum_dist_ofLp {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    dist x y ≤ ∑ i, dist (x i) (y i) := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff]
  exact ⟨Finset.sum_nonneg fun i _ ↦ dist_nonneg,
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ dist_nonneg⟩

/-- **Convergence in measure from the coordinates**: if each coordinate of `Y_k` converges in
measure to the same coordinate of `X`, then `Y_k → X` in measure in `EuclideanSpace ℝ (Fin n)`. -/
theorem tendstoInMeasure_euclidean_of_forall_coord {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n : ℕ} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {X : Ω → EuclideanSpace ℝ (Fin n)}
    (h : ∀ i, TendstoInMeasure P (fun k ω ↦ Y k ω i) atTop (fun ω ↦ X ω i)) :
    TendstoInMeasure P Y atTop X := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hδ : 0 < ε / (n + 1) := by positivity
  have hsub : ∀ k, {ω | ε ≤ dist (Y k ω) (X ω)} ⊆
      ⋃ i, {ω | ε / (n + 1) ≤ dist (Y k ω i) (X ω i)} := by
    intro k ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra hne
    push Not at hne
    have h1 : ∑ i, dist (Y k ω i) (X ω i) ≤ ∑ _i : Fin n, ε / (n + 1) :=
      Finset.sum_le_sum fun i _ ↦ (hne i).le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (n : ℝ) * (ε / (n + 1)) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith [dist_le_sum_dist_ofLp (Y k ω) (X ω)]
  have hlim : Tendsto (fun k ↦ ∑ i, P {ω | ε / (n + 1) ≤ dist (Y k ω i) (X ω i)}) atTop
      (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun i _ ↦ (tendstoInMeasure_iff_dist.1 (h i)) _ hδ
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun k ↦ (measure_mono (hsub k)).trans (measure_iUnion_fintype_le _ _)

end AnalysisBase.Stochastic
