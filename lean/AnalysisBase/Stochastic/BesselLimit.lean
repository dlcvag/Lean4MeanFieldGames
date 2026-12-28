/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoProcessMultidim
import AnalysisBase.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.ItoIntegralWContinuity
import AnalysisBase.Stochastic.ItoIntegralWLinear

/-!
# The Bessel process as a limit of smoothed norms

Øksendal, *Stochastic Differential Equations*, Example 4.2.2: for an `n`-dimensional Brownian
motion `B = (B_1, …, B_n)`, `n ≥ 2`, the distance `R = |B|` to the origin is the Itô process
`dR = ∑ᵢ (Bᵢ / R) dBᵢ + (n - 1) / (2R) dt`. The norm is not `C²` at the origin, and the book
argues that `B` never hits it (Exercise 9.7). The proof here takes another route: it applies the
general Itô formula to the smooth functions `g_δ(x) = √(|x|² + δ²)`, `δ > 0`, whose gradient is
`x / g_δ(x)` and whose half Laplacian is `(n - 1) / (2 g_δ) + δ² / (2 g_δ³)`, and lets `δ → 0`.

This file proves the limit `δ → 0`. It takes the other two steps of that proof as hypotheses, the
Itô formula for `g_δ(B)`, for every `δ > 0`, and the moment bound `E ∫_0^t |B_s|⁻¹ ds < ∞`, for
every `t`, and concludes that `R` is the Itô process above. It assumes nothing about `n`: the
moment bound holds only for `n ≥ 2`. Where `B_s = 0` the quotients take Lean's value `0`; the
moment bound makes that set of times null, almost surely.

## Main results

* `AnalysisBase.Stochastic.isItoProcessMultidim_bessel_of_smooth`: if `g_δ(B)` satisfies the Itô
  formula for every `δ > 0`, and `E ∫_0^t |B_s|⁻¹ ds < ∞` for every `t`, then `R = |B|` is the Itô
  process `dR = ∑ᵢ (Bᵢ / R) dBᵢ + (n - 1) / (2R) dt`.

## Method

Almost surely, `∫_0^t |B_s|⁻¹ ds < ∞` for every `t`: then `B_s ≠ 0` for almost every `s ≤ t`,
and `s ↦ |B_s|⁻¹` is integrable on `[0, t]`. This gives (4.1.5) for the drift, and the diffusion
`Bᵢ / |B|` is bounded by `1`. For the integrated formula, let `δ_k → 0`. As `k → ∞`,
`g_{δ_k}(B_t) → |B_t|` and `g_{δ_k}(B_0) → |B_0|`; the drift integrals converge by dominated
convergence, with the bound `(|n - 1| + 1) |B_s|⁻¹`; and `Bᵢ / g_{δ_k}(B)` is bounded by `1` and
tends to `Bᵢ / |B|` wherever `B ≠ 0`, so `∫_0^t (Bᵢ / g_{δ_k}(B) - Bᵢ / |B|)² ds → 0` almost
surely, and the integrals `∫_0^t Bᵢ / g_{δ_k}(B) dBᵢ` tend to `∫_0^t Bᵢ / |B| dBᵢ` in
probability, by the continuity of the integral on `W(0, t)`. Along a subsequence on which the
sums over `i` converge almost surely, the formulas for `g_{δ_k}` identify the limit.
-/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

section Helpers

/-! ### The smoothed norm `√(a² + δ²)` -/

/-- `a ≤ √(a² + δ²)`. -/
private lemma bessel_le_sqrt (a δ : ℝ) : a ≤ Real.sqrt (a ^ 2 + δ ^ 2) :=
  (le_abs_self a).trans (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ)))

/-- `δ ≤ √(a² + δ²)`. -/
private lemma bessel_le_sqrt' (a δ : ℝ) : δ ≤ Real.sqrt (a ^ 2 + δ ^ 2) := by
  rw [add_comm]
  exact bessel_le_sqrt δ a

/-- `√(a² + δ_k²) → a` when `a ≥ 0` and `δ_k → 0`. -/
private lemma bessel_tendsto_sqrt {a : ℝ} (ha : 0 ≤ a) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k ↦ Real.sqrt (a ^ 2 + δ k ^ 2)) atTop (𝓝 a) := by
  have h : Tendsto (fun k ↦ a ^ 2 + δ k ^ 2) atTop (𝓝 (a ^ 2 + 0 ^ 2)) :=
    tendsto_const_nhds.add (hδ.pow 2)
  have h2 := h.sqrt
  rwa [zero_pow two_ne_zero, add_zero, Real.sqrt_sq ha] at h2

/-- The drift bound: if `0 < a ≤ g` and `0 ≤ δ ≤ g`, then
`|c / (2g) + δ² / (2g³)| ≤ (|c| + 1) a⁻¹`. -/
private lemma bessel_abs_drift_le {a g δ : ℝ} (ha : 0 < a) (hag : a ≤ g) (hδ : 0 ≤ δ)
    (hδg : δ ≤ g) (c : ℝ) :
    |c / (2 * g) + δ ^ 2 / (2 * g ^ 3)| ≤ (|c| + 1) * a⁻¹ := by
  have hg0 : 0 < g := ha.trans_le hag
  have h2g : 0 < 2 * g := by linarith
  have hg3 : 0 < g ^ 3 := pow_pos hg0 3
  have h2g3 : 0 < 2 * g ^ 3 := by linarith
  have h1 : |c / (2 * g)| ≤ |c| * a⁻¹ := by
    rw [abs_div, abs_of_pos h2g, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ ha (by linarith)) (abs_nonneg c)
  have h2 : |δ ^ 2 / (2 * g ^ 3)| ≤ a⁻¹ := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg δ) h2g3.le), div_le_iff₀ h2g3,
      ← div_eq_inv_mul, le_div_iff₀ ha]
    have hδ2 : δ * δ ≤ g * g := mul_le_mul hδg hδg hδ hg0.le
    nlinarith [mul_le_mul hδ2 hag ha.le (mul_self_nonneg g)]
  calc |c / (2 * g) + δ ^ 2 / (2 * g ^ 3)| ≤ |c / (2 * g)| + |δ ^ 2 / (2 * g ^ 3)| :=
        abs_add_le _ _
    _ ≤ |c| * a⁻¹ + a⁻¹ := add_le_add h1 h2
    _ = (|c| + 1) * a⁻¹ := by ring

/-- The drift of `g_δ` at a point of norm `a > 0` is at most `(|c| + 1) a⁻¹`, for `δ > 0`. -/
private lemma bessel_abs_smooth_drift_le {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (c : ℝ) :
    |c / (2 * Real.sqrt (a ^ 2 + δ ^ 2)) + δ ^ 2 / (2 * Real.sqrt (a ^ 2 + δ ^ 2) ^ 3)| ≤
      (|c| + 1) * a⁻¹ :=
  bessel_abs_drift_le ha (bessel_le_sqrt a δ) hδ.le (bessel_le_sqrt' a δ) c

/-- The drift of `g_{δ_k}` at a point of norm `a > 0` tends to `c / (2a)` as `δ_k → 0`. -/
private lemma bessel_tendsto_smooth_drift {a : ℝ} (ha : 0 < a) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (c : ℝ) :
    Tendsto (fun k ↦ c / (2 * Real.sqrt (a ^ 2 + δ k ^ 2)) +
      δ k ^ 2 / (2 * Real.sqrt (a ^ 2 + δ k ^ 2) ^ 3)) atTop (𝓝 (c / (2 * a))) := by
  have hg := bessel_tendsto_sqrt ha.le hδ
  have h1 : Tendsto (fun k ↦ c / (2 * Real.sqrt (a ^ 2 + δ k ^ 2))) atTop
      (𝓝 (c / (2 * a))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.mul hg) (mul_pos two_pos ha).ne'
  have h2 : Tendsto (fun k ↦ δ k ^ 2 / (2 * Real.sqrt (a ^ 2 + δ k ^ 2) ^ 3)) atTop
      (𝓝 (0 ^ 2 / (2 * a ^ 3))) :=
    (hδ.pow 2).div (tendsto_const_nhds.mul (hg.pow 3)) (mul_pos two_pos (pow_pos ha 3)).ne'
  have h3 := h1.add h2
  rwa [zero_pow two_ne_zero, zero_div, add_zero] at h3

/-! ### Coordinates divided by the norm -/

/-- A coordinate of `x`, divided by a number at least `‖x‖`, has absolute value at most `1`. -/
private lemma bessel_abs_coord_div_le_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (l : Fin n)
    {b : ℝ} (hb : ‖x‖ ≤ b) : |x l / b| ≤ 1 := by
  have hb0 : 0 ≤ b := (norm_nonneg x).trans hb
  have h := PiLp.norm_apply_le x l
  rw [Real.norm_eq_abs] at h
  rw [abs_div, abs_of_nonneg hb0]
  exact div_le_one_of_le₀ (h.trans hb) hb0

/-- A measurable function of a jointly measurable adapted process is jointly measurable and
adapted. -/
private lemma bessel_measurable_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ}
    (hBm : Measurable (Function.uncurry B)) (hBa : Adapted ℱ B)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Measurable φ) :
    Measurable (Function.uncurry fun (s : ℝ≥0) ω ↦ φ (B s ω)) ∧
      Adapted ℱ fun (s : ℝ≥0) ω ↦ φ (B s ω) :=
  ⟨hφ.comp hBm, fun s ↦ hφ.comp (hBa s)⟩

/-- A jointly measurable adapted process bounded by `1` is in the class `W(0, T)`. -/
private lemma bessel_mem_itoClassW {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f) (hf : ∀ s ω, |f s ω| ≤ 1)
    (T : ℝ≥0) : f ∈ itoClassW ℱ P 0 T := by
  refine ⟨hfm, hfa, ae_of_all _ fun ω ↦ ?_⟩
  calc ∫⁻ s, ENNReal.ofReal (f s ω ^ 2) ∂(timeVolume 0 T)
      ≤ ∫⁻ _, 1 ∂(timeVolume 0 T) := by
        refine lintegral_mono fun s ↦ ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((sq_le_one_iff_abs_le_one _).2 (hf s ω))
    _ < ∞ := by
        rw [lintegral_one]
        exact measure_lt_top _ _

/-! ### Paths with `∫ ‖B_s‖⁻¹ ds < ∞` -/

/-- If `∫ ‖b_s‖⁻¹ ds < ∞`, where `‖0‖⁻¹ = ∞`, then `b_s ≠ 0` for almost every `s`. -/
private lemma bessel_ae_ne_zero {n : ℕ} {b : ℝ≥0 → EuclideanSpace ℝ (Fin n)} (hb : Measurable b)
    {μ : Measure ℝ≥0} (h : ∫⁻ s, (‖b s‖ₑ)⁻¹ ∂μ < ∞) : ∀ᵐ s ∂μ, b s ≠ 0 := by
  filter_upwards [ae_lt_top hb.enorm.inv h.ne] with s hs h0
  change (‖b s‖ₑ)⁻¹ < ∞ at hs
  rw [h0, enorm_zero, ENNReal.inv_zero] at hs
  exact lt_irrefl _ hs

/-- If `∫ ‖b_s‖⁻¹ ds < ∞`, then `s ↦ ‖b_s‖⁻¹` is integrable. -/
private lemma bessel_integrable_inv_norm {n : ℕ} {b : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hb : Measurable b) {μ : Measure ℝ≥0} (h : ∫⁻ s, (‖b s‖ₑ)⁻¹ ∂μ < ∞) :
    Integrable (fun s ↦ ‖b s‖⁻¹) μ := by
  have h1 := integrable_toReal_of_lintegral_ne_top hb.enorm.inv.aemeasurable h.ne
  simpa only [Pi.inv_apply, ENNReal.toReal_inv, toReal_enorm] using h1

/-- If `∫ ‖b_s‖⁻¹ ds < ∞`, then the drift `s ↦ c / (2‖b_s‖)` is integrable. -/
private lemma bessel_integrable_drift {n : ℕ} {b : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hb : Measurable b) {μ : Measure ℝ≥0} (h : ∫⁻ s, (‖b s‖ₑ)⁻¹ ∂μ < ∞) (c : ℝ) :
    Integrable (fun s ↦ c / (2 * ‖b s‖)) μ := by
  refine ((bessel_integrable_inv_norm hb h).const_mul |c|).mono'
    (measurable_const.div (measurable_const.mul hb.norm)).aestronglyMeasurable
    (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (mul_nonneg zero_le_two (norm_nonneg _)),
    div_eq_mul_inv]
  rcases (norm_nonneg (b s)).eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  · exact mul_le_mul_of_nonneg_left (inv_anti₀ h0 (by linarith)) (abs_nonneg c)

/-- Almost surely, `∫_0^t ‖B_s‖⁻¹ ds < ∞` for every `t`, if its expectation is finite for every
`t`. -/
private lemma bessel_ae_lintegral_inv_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hBm : Measurable (Function.uncurry B))
    (hinv : ∀ t : ℝ≥0, ∫⁻ ω, ∫⁻ s, (‖B s ω‖ₑ)⁻¹ ∂(timeVolume 0 t) ∂P < ∞) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s, (‖B s ω‖ₑ)⁻¹ ∂(timeVolume 0 t) < ∞ := by
  have hmeas : ∀ t : ℝ≥0, Measurable fun ω ↦ ∫⁻ s, (‖B s ω‖ₑ)⁻¹ ∂(timeVolume 0 t) :=
    fun t ↦ Measurable.lintegral_prod_left (f := fun (s : ℝ≥0) ω ↦ (‖B s ω‖ₑ)⁻¹)
      hBm.enorm.inv
  have hN : ∀ᵐ ω ∂P, ∀ N : ℕ, ∫⁻ s, (‖B s ω‖ₑ)⁻¹ ∂(timeVolume 0 (N : ℝ≥0)) < ∞ :=
    ae_all_iff.2 fun N ↦ ae_lt_top (hmeas N) (hinv N).ne
  filter_upwards [hN] with ω hω t
  obtain ⟨N, hN⟩ := exists_nat_ge t
  have hle : timeVolume 0 t ≤ timeVolume 0 (N : ℝ≥0) := by
    unfold timeVolume
    exact Measure.restrict_mono (Set.Icc_subset_Icc_right hN) le_rfl
  exact (lintegral_mono' hle le_rfl).trans_lt (hω N)

/-- Along a path with `b_s ≠ 0` for almost every `s`, under a finite measure,
`∫ (b_{s,l} / √(‖b_s‖² + δ_k²) - b_{s,l} / ‖b_s‖)² ds → 0` as `δ_k → 0`. -/
private lemma bessel_tendsto_lintegral_sq_sub {n : ℕ} {b : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hb : Measurable b) {μ : Measure ℝ≥0} [IsFiniteMeasure μ] (h : ∀ᵐ s ∂μ, b s ≠ 0)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (l : Fin n) :
    Tendsto (fun k ↦ ∫⁻ s, ENNReal.ofReal
      ((b s l / Real.sqrt (‖b s‖ ^ 2 + δ k ^ 2) - b s l / ‖b s‖) ^ 2) ∂μ) atTop (𝓝 0) := by
  have hbl : Measurable fun s ↦ b s l := (PiLp.continuous_apply 2 _ l).measurable.comp hb
  have hbn : Measurable fun s ↦ ‖b s‖ := hb.norm
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun k s ↦ ENNReal.ofReal
      ((b s l / Real.sqrt (‖b s‖ ^ 2 + δ k ^ 2) - b s l / ‖b s‖) ^ 2))
    (f := fun _ ↦ 0) (fun _ ↦ ENNReal.ofReal 4)
    (fun k ↦ ENNReal.measurable_ofReal.comp
      (((hbl.div ((hbn.pow_const 2).add_const _).sqrt).sub (hbl.div hbn)).pow_const 2))
    (fun k ↦ ae_of_all _ fun s ↦ ENNReal.ofReal_le_ofReal ?_)
    (by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ?_
  · simpa using hlim
  · obtain ⟨h1a, h1b⟩ := abs_le.1
      (bessel_abs_coord_div_le_one (b s) l (bessel_le_sqrt ‖b s‖ (δ k)))
    obtain ⟨h2a, h2b⟩ := abs_le.1 (bessel_abs_coord_div_le_one (b s) l le_rfl)
    calc (b s l / Real.sqrt (‖b s‖ ^ 2 + δ k ^ 2) - b s l / ‖b s‖) ^ 2 ≤ 2 ^ 2 :=
          sq_le_sq' (by linarith) (by linarith)
      _ = 4 := by norm_num
  · filter_upwards [h] with s hs
    have hpos : 0 < ‖b s‖ := norm_pos_iff.2 hs
    have h1 : Tendsto (fun k ↦ b s l / Real.sqrt (‖b s‖ ^ 2 + δ k ^ 2)) atTop
        (𝓝 (b s l / ‖b s‖)) :=
      tendsto_const_nhds.div (bessel_tendsto_sqrt (norm_nonneg _) hδ) hpos.ne'
    have h2 : Tendsto (fun k ↦ (b s l / Real.sqrt (‖b s‖ ^ 2 + δ k ^ 2) - b s l / ‖b s‖) ^ 2)
        atTop (𝓝 ((b s l / ‖b s‖ - b s l / ‖b s‖) ^ 2)) :=
      (h1.sub_const _).pow 2
    rw [sub_self, zero_pow two_ne_zero] at h2
    have h3 := ENNReal.tendsto_ofReal h2
    rwa [ENNReal.ofReal_zero] at h3

/-- Along a path with `∫ ‖b_s‖⁻¹ ds < ∞`, the drift integrals of `√(‖b‖² + δ_k²)` tend to the
drift integral of `‖b‖`, by dominated convergence. -/
private lemma bessel_tendsto_integral_drift {n : ℕ} {b : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hb : Measurable b) {μ : Measure ℝ≥0} (h : ∫⁻ s, (‖b s‖ₑ)⁻¹ ∂μ < ∞)
    {δ : ℕ → ℝ} (hδ0 : ∀ k, 0 < δ k) (hδ : Tendsto δ atTop (𝓝 0)) (c : ℝ) :
    Tendsto (fun k ↦ ∫ s, (c / (2 * Real.sqrt (‖b s‖ ^ 2 + δ k ^ 2)) +
        δ k ^ 2 / (2 * Real.sqrt (‖b s‖ ^ 2 + δ k ^ 2) ^ 3)) ∂μ) atTop
      (𝓝 (∫ s, c / (2 * ‖b s‖) ∂μ)) := by
  have hne := bessel_ae_ne_zero hb h
  have hbn : Measurable fun s ↦ ‖b s‖ := hb.norm
  refine tendsto_integral_of_dominated_convergence
    (F := fun k s ↦ c / (2 * Real.sqrt (‖b s‖ ^ 2 + δ k ^ 2)) +
      δ k ^ 2 / (2 * Real.sqrt (‖b s‖ ^ 2 + δ k ^ 2) ^ 3))
    (f := fun s ↦ c / (2 * ‖b s‖)) (fun s ↦ (|c| + 1) * ‖b s‖⁻¹) (fun k ↦ ?_)
    ((bessel_integrable_inv_norm hb h).const_mul _) (fun k ↦ ?_) ?_
  · have hg : Measurable fun s ↦ Real.sqrt (‖b s‖ ^ 2 + δ k ^ 2) :=
      ((hbn.pow_const 2).add_const _).sqrt
    exact ((measurable_const.div (measurable_const.mul hg)).add
      (measurable_const.div (measurable_const.mul (hg.pow_const 3)))).aestronglyMeasurable
  · filter_upwards [hne] with s hs
    rw [Real.norm_eq_abs]
    exact bessel_abs_smooth_drift_le (norm_pos_iff.2 hs) (hδ0 k) c
  · filter_upwards [hne] with s hs
    exact bessel_tendsto_smooth_drift (norm_pos_iff.2 hs) hδ c

end Helpers

/-- **The Bessel process, from the Itô formula for the smoothed norms** (Øksendal,
Example 4.2.2): let `B` be an `n`-dimensional Brownian motion for `ℱ`, jointly measurable, and let
`R = |B|`, as a process in `ℝ¹`. Suppose that `E ∫_0^t |B_s|⁻¹ ds < ∞` for every `t`, and that for
every `δ > 0` the function `g_δ(x) = √(|x|² + δ²)` satisfies the Itô formula
`g_δ(B_t) = g_δ(B_0) + ∫_0^t ((n - 1) / (2 g_δ(B_s)) + δ² / (2 g_δ(B_s)³)) ds +
∑ᵢ ∫_0^t Bᵢ / g_δ(B) dBᵢ` almost surely, for every `t`. Then `R` is the Itô process
`dR = ∑ᵢ (Bᵢ / R) dBᵢ + (n - 1) / (2R) dt`. -/
theorem isItoProcessMultidim_bessel_of_smooth {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    {R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} (hR : ∀ t ω, R t ω 0 = ‖B t ω‖)
    (hinv : ∀ t : ℝ≥0, ∫⁻ ω, ∫⁻ s, (‖B s ω‖ₑ)⁻¹ ∂(timeVolume 0 t) ∂P < ∞)
    (hsmooth : ∀ δ : ℝ, 0 < δ → ∀ t : ℝ≥0,
      (fun ω ↦ Real.sqrt (‖B t ω‖ ^ 2 + δ ^ 2)) =ᵐ[P] fun ω ↦
        Real.sqrt (‖B 0 ω‖ ^ 2 + δ ^ 2) +
        ∫ s, (((n : ℝ) - 1) / (2 * Real.sqrt (‖B s ω‖ ^ 2 + δ ^ 2)) +
          δ ^ 2 / (2 * Real.sqrt (‖B s ω‖ ^ 2 + δ ^ 2) ^ 3)) ∂(timeVolume 0 t) +
        ∑ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
          (fun s ω ↦ B s ω l / Real.sqrt (‖B s ω‖ ^ 2 + δ ^ 2)) ω) :
    IsItoProcessMultidim R (fun _ t ω ↦ ((n : ℝ) - 1) / (2 * ‖B t ω‖))
      (fun _ i t ω ↦ B t ω i / ‖B t ω‖) B ℱ P := by
  have := hB.iIndepFun_coord.isProbabilityMeasure
  have hcoord : ∀ l : Fin n, Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ x l :=
    fun l ↦ (PiLp.continuous_apply 2 _ l).measurable
  have hnorm : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ := continuous_norm.measurable
  have hgood : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s, (‖B s ω‖ₑ)⁻¹ ∂(timeVolume 0 t) < ∞ :=
    bessel_ae_lintegral_inv_lt_top hBm hinv
  -- the diffusion `B_l / ‖B‖` is bounded by `1`, so it is in `W(0, T)`
  have hW : ∀ (l : Fin n) (T : ℝ≥0),
      (fun (s : ℝ≥0) ω ↦ B s ω l / ‖B s ω‖) ∈ itoClassW ℱ P 0 T := by
    intro l T
    obtain ⟨hm, ha⟩ := bessel_measurable_adapted hBm hB.adapted ((hcoord l).div hnorm)
    exact bessel_mem_itoClassW hm ha (fun s ω ↦ bessel_abs_coord_div_le_one (B s ω) l le_rfl) T
  -- the drift is jointly measurable and adapted
  have hdrift := bessel_measurable_adapted hBm hB.adapted
    (φ := fun x ↦ ((n : ℝ) - 1) / (2 * ‖x‖)) (measurable_const.div (measurable_const.mul hnorm))
  refine
    { mem_itoClassW := fun _ l T ↦ hW l T
      measurable_drift := fun _ ↦ hdrift.1
      adapted_drift := fun _ ↦ hdrift.2
      ae_lintegral_drift_lt_top := fun _ ↦ ?_
      ae_eq := fun i t ↦ ?_ }
  · -- (4.1.5): the drift is integrable on `[0, t]` along almost every path
    filter_upwards [hgood] with ω hω t
    exact (bessel_integrable_drift hBm.of_uncurry_right (hω t) ((n : ℝ) - 1)).2
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain ⟨δ, hδ0, hδlim⟩ : ∃ δ : ℕ → ℝ, (∀ k, 0 < δ k) ∧ Tendsto δ atTop (𝓝 0) :=
      ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ Nat.one_div_pos_of_nat,
        tendsto_one_div_add_atTop_nhds_zero_nat⟩
    -- the Itô formula for each `g_{δ_k}`, for all `k` at once
    have hform : ∀ᵐ ω ∂P, ∀ k : ℕ, Real.sqrt (‖B t ω‖ ^ 2 + δ k ^ 2) =
        Real.sqrt (‖B 0 ω‖ ^ 2 + δ k ^ 2) +
        ∫ s, (((n : ℝ) - 1) / (2 * Real.sqrt (‖B s ω‖ ^ 2 + δ k ^ 2)) +
          δ k ^ 2 / (2 * Real.sqrt (‖B s ω‖ ^ 2 + δ k ^ 2) ^ 3)) ∂(timeVolume 0 t) +
        ∑ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
          (fun s ω ↦ B s ω l / Real.sqrt (‖B s ω‖ ^ 2 + δ k ^ 2)) ω :=
      ae_all_iff.2 fun k ↦ hsmooth (δ k) (hδ0 k) t
    -- the smoothed diffusions are bounded by `1`, so they are in `W(0, t)`
    have hWk : ∀ (k : ℕ) (l : Fin n), (fun (s : ℝ≥0) ω ↦
        B s ω l / Real.sqrt (‖B s ω‖ ^ 2 + δ k ^ 2)) ∈ itoClassW ℱ P 0 t := by
      intro k l
      obtain ⟨hm, ha⟩ := bessel_measurable_adapted hBm hB.adapted
        ((hcoord l).div ((hnorm.pow_const 2).add_const (δ k ^ 2)).sqrt)
      exact bessel_mem_itoClassW hm ha
        (fun s ω ↦ bessel_abs_coord_div_le_one (B s ω) l (bessel_le_sqrt _ _)) t
    -- the integrals of the smoothed diffusions converge in probability
    have hconv : ∀ l, TendstoInMeasure P (fun k ↦ itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ B s ω l / Real.sqrt (‖B s ω‖ ^ 2 + δ k ^ 2))) atTop
        (itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t (fun s ω ↦ B s ω l / ‖B s ω‖)) := by
      intro l
      refine tendstoInMeasure_itoIntegralW_of_tendsto (hB.isFilteredPreBrownianReal_coord l)
        zero_le (F := fun k s ω ↦ B s ω l / Real.sqrt (‖B s ω‖ ^ 2 + δ k ^ 2))
        (fun k ↦ hWk k l) (fun ω ↦ (hW l t).1.of_uncurry_right.aemeasurable) ?_
      intro ε hε
      have hmeas : ∀ k : ℕ, MeasurableSet {ω | ENNReal.ofReal ε ≤ ∫⁻ (s : ℝ≥0), ENNReal.ofReal
          ((B s ω l / Real.sqrt (‖B s ω‖ ^ 2 + δ k ^ 2) - B s ω l / ‖B s ω‖) ^ 2)
          ∂(timeVolume 0 t)} := by
        intro k
        refine measurableSet_le measurable_const ?_
        exact Measurable.lintegral_prod_left (f := fun (s : ℝ≥0) ω ↦ ENNReal.ofReal
          ((B s ω l / Real.sqrt (‖B s ω‖ ^ 2 + δ k ^ 2) - B s ω l / ‖B s ω‖) ^ 2))
          (ENNReal.measurable_ofReal.comp (((hWk k l).1.sub (hW l t).1).pow_const 2))
      have h0 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P)
        (L := atTop) (A := ∅) MeasurableSet.empty hmeas ?_
      · simpa using h0
      · filter_upwards [hgood] with ω hω
        have hY := bessel_tendsto_lintegral_sq_sub (hBm.of_uncurry_right (y := ω))
          (bessel_ae_ne_zero hBm.of_uncurry_right (hω t)) hδlim l
        filter_upwards [hY.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))] with k hk
        simp only [Set.mem_empty_iff_false, iff_false, not_le]
        exact hk
    -- a subsequence converges almost surely; along it the formulas identify the limit
    obtain ⟨ns, hns, hae⟩ :=
      (tendstoInMeasure_finset_sum Finset.univ fun l _ ↦ hconv l).exists_seq_tendsto_ae
    filter_upwards [hae, hform, hgood] with ω hωae hωform hωgood
    have hbω : Measurable fun s ↦ B s ω := hBm.of_uncurry_right
    have hT : Tendsto (fun a ↦ Real.sqrt (‖B t ω‖ ^ 2 + δ (ns a) ^ 2)) atTop
        (𝓝 ‖B t ω‖) :=
      (bessel_tendsto_sqrt (norm_nonneg (B t ω)) hδlim).comp hns.tendsto_atTop
    have h0 : Tendsto (fun a ↦ Real.sqrt (‖B 0 ω‖ ^ 2 + δ (ns a) ^ 2)) atTop
        (𝓝 ‖B 0 ω‖) :=
      (bessel_tendsto_sqrt (norm_nonneg (B 0 ω)) hδlim).comp hns.tendsto_atTop
    have hD : Tendsto (fun a ↦ ∫ s, (((n : ℝ) - 1) /
          (2 * Real.sqrt (‖B s ω‖ ^ 2 + δ (ns a) ^ 2)) +
        δ (ns a) ^ 2 / (2 * Real.sqrt (‖B s ω‖ ^ 2 + δ (ns a) ^ 2) ^ 3)) ∂(timeVolume 0 t))
        atTop (𝓝 (∫ s, ((n : ℝ) - 1) / (2 * ‖B s ω‖) ∂(timeVolume 0 t))) :=
      (bessel_tendsto_integral_drift hbω (hωgood t) hδ0 hδlim ((n : ℝ) - 1)).comp
        hns.tendsto_atTop
    have hlim : Tendsto (fun a ↦ ∑ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ B s ω l / Real.sqrt (‖B s ω‖ ^ 2 + δ (ns a) ^ 2)) ω) atTop
        (𝓝 (‖B t ω‖ - ‖B 0 ω‖ - ∫ s, ((n : ℝ) - 1) / (2 * ‖B s ω‖) ∂(timeVolume 0 t))) := by
      refine ((hT.sub h0).sub hD).congr fun a ↦ ?_
      have := hωform (ns a)
      linarith
    have huniq := tendsto_nhds_unique hlim hωae
    change R t ω 0 = R 0 ω 0 + ∫ s, ((n : ℝ) - 1) / (2 * ‖B s ω‖) ∂(timeVolume 0 t) +
      ∑ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t (fun s ω ↦ B s ω l / ‖B s ω‖) ω
    rw [hR, hR]
    linarith

end AnalysisBase.Stochastic
