/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.FilteredBrownianMotion
import AnalysisBase.Stochastic.IteratedLogarithmLower
import AnalysisBase.Stochastic.IteratedLogarithmUpper

/-!
# The long-time behaviour of geometric Brownian motion

Øksendal, *Stochastic Differential Equations*, Example 5.1.1: the asymptotics of the solution
`N_t = N_0 exp ((r - ½α²) t + α B_t)` of the equation `dN_t = r N_t dt + α N_t dB_t`, for a real
Brownian motion `B`, as consequences of the law of the iterated logarithm (Theorem 5.1.2).

The two halves of the law give, almost surely, `|B_t| ≤ 2 √(2 t log log t)` for large `t`, hence
`B_t / t → 0` (`√(2 t log log t) = o(t)`), and `B_t ≥ ½ √(2 t log log t)` as well as
`-B_t ≥ ½ √(2 t log log t)` for arbitrarily large `t`, hence `B_t` takes every large positive and
every large negative value infinitely often. If `r ≠ ½α²` the linear drift `(r - ½α²) t` dominates
`α B_t`, and `N_t` tends to `∞` or to `0`; if `r = ½α²` only `α B_t` is left in the exponent.

## Main results

* `AnalysisBase.Stochastic.tendsto_geometricBrownian_atTop`: if `r > ½α²` and `N_0 > 0`, then
  `N_t → ∞` almost surely (Øksendal, Example 5.1.1 (i)).
* `AnalysisBase.Stochastic.tendsto_geometricBrownian_zero`: if `r < ½α²`, then `N_t → 0` almost
  surely (Example 5.1.1 (ii)).
* `AnalysisBase.Stochastic.frequently_geometricBrownian_ge_and_le`: if `r = ½α²`, `α ≠ 0` and
  `N_0 > 0`, then almost surely `N_t ≥ C` and `N_t ≤ c` for arbitrarily large `t`, for every `C` and
  every `c > 0` (Example 5.1.1 (iii)).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace AnalysisBase.Stochastic

/-- The coercion `ℝ≥0 → ℝ` tends to `∞` along `atTop`. -/
private theorem tendsto_coe_nnreal_atTop : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
  NNReal.tendsto_coe_atTop.2 tendsto_id

/-- For `a > 0` there is `e > 0` with `|α| e ≤ a`. -/
private theorem exists_pos_mul_abs_le (α a : ℝ) (ha : 0 < a) : ∃ e : ℝ, 0 < e ∧ |α| * e ≤ a := by
  refine ⟨a / (|α| + 1), by positivity, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg α]

/-- `√(2 t log log t) > 0` for `t > e`. -/
private theorem sqrt_two_mul_log_log_pos {t : ℝ} (ht : Real.exp 1 < t) :
    0 < √(2 * t * Real.log (Real.log t)) := by
  have ht0 : 0 < t := lt_trans (Real.exp_pos 1) ht
  have h1 : 1 < Real.log t := (Real.lt_log_iff_exp_lt ht0).2 ht
  have h2 : 0 < Real.log (Real.log t) := Real.log_pos h1
  exact Real.sqrt_pos.2 (by positivity)

/-- `√(2 t log log t) ≤ ε t` for large `t`, for every `ε > 0`. -/
private theorem eventually_sqrt_two_mul_log_log_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ≥0 in atTop, √(2 * t * Real.log (Real.log t)) ≤ ε * t := by
  have h1 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ ε ^ 2 / 2 * x := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (by positivity : 0 < ε ^ 2 / 2),
      eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1), id,
      Real.norm_of_nonneg (zero_le_one.trans hx1)] at hx
    exact hx
  have h2 : ∀ᶠ x : ℝ in atTop, √(2 * x * Real.log (Real.log x)) ≤ ε * x := by
    filter_upwards [h1, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hlog : 0 < Real.log x := Real.log_pos hx1
    have hll : Real.log (Real.log x) ≤ Real.log x :=
      (Real.log_le_sub_one_of_pos hlog).trans (by linarith)
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc 2 * x * Real.log (Real.log x) ≤ 2 * x * (ε ^ 2 / 2 * x) :=
          mul_le_mul_of_nonneg_left (hll.trans hx) (by positivity)
      _ = (ε * x) ^ 2 := by ring
  exact tendsto_coe_nnreal_atTop.eventually h2

/-- Almost surely, `|B_t| ≤ ε t` for large `t`, for every `ε > 0`. -/
private theorem ae_eventually_abs_le_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ≥0 in atTop, |B t ω| ≤ ε * t := by
  have hF := isFilteredPreBrownianReal_natural hB.toIsPreBrownianReal
    fun t ↦ (hBm t).stronglyMeasurable
  have hB' := hB.neg
  have hF' := isFilteredPreBrownianReal_natural hB'.toIsPreBrownianReal
    fun t ↦ (hBm t).neg.stronglyMeasurable
  filter_upwards [hF.ae_eventually_div_sqrt_two_mul_log_log_le hB.cont,
    hF'.ae_eventually_div_sqrt_two_mul_log_log_le hB'.cont] with ω h1 h2 ε hε
  have e4 : ∀ᶠ t : ℝ≥0 in atTop, Real.exp 1 < t :=
    tendsto_coe_nnreal_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [h1 1 one_pos, h2 1 one_pos, eventually_sqrt_two_mul_log_log_le (ε / 2)
    (half_pos hε), e4] with t a b c d
  have hp := sqrt_two_mul_log_log_pos d
  simp only [Pi.neg_apply] at b
  rw [div_le_iff₀ hp] at a b
  rw [abs_le]
  constructor <;> linarith

/-- Almost surely, `B_t ≥ M` for arbitrarily large `t`, for every `M`. -/
private theorem ae_frequently_ge {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P, ∀ M : ℝ, ∃ᶠ t : ℝ≥0 in atTop, M ≤ B t ω := by
  filter_upwards [ae_frequently_le_div_sqrt_two_mul_log_log hB hBm] with ω h M
  have ev : ∀ᶠ t : ℝ≥0 in atTop, Real.exp (Real.exp 1) ≤ t ∧ (2 * |M| + 1) ^ 2 ≤ t :=
    (tendsto_coe_nnreal_atTop.eventually_ge_atTop _).and
      (tendsto_coe_nnreal_atTop.eventually_ge_atTop _)
  refine ((h (1 / 2) (by norm_num)).and_eventually ev).mono ?_
  rintro t ⟨h1, h2, h3⟩
  have ht0 : 0 < (t : ℝ) := lt_of_lt_of_le (Real.exp_pos _) h2
  have hl1 : Real.exp 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).2 h2
  have hl2 : 1 ≤ Real.log (Real.log t) :=
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hl1)).2 hl1
  have hy : 2 * |M| + 1 ≤ √(2 * t * Real.log (Real.log t)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hp : 0 < √(2 * t * Real.log (Real.log t)) := lt_of_lt_of_le (by positivity) hy
  rw [le_div_iff₀ hp] at h1
  linarith [le_abs_self M]

/-- Almost surely, `B_t` takes every value `M` from above and from below at arbitrarily large
times. -/
private theorem ae_frequently_ge_and_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P, ∀ M : ℝ, (∃ᶠ t : ℝ≥0 in atTop, M ≤ B t ω) ∧ ∃ᶠ t : ℝ≥0 in atTop, B t ω ≤ M := by
  filter_upwards [ae_frequently_ge hB.toIsPreBrownianReal hBm,
    ae_frequently_ge hB.neg.toIsPreBrownianReal fun t ↦ (hBm t).neg] with ω h1 h2 M
  refine ⟨h1 M, (h2 (-M)).mono fun t ht ↦ ?_⟩
  simp only [Pi.neg_apply] at ht
  linarith

/-- Multiplying a function that is frequently above and below every value by `α ≠ 0` keeps this
property. -/
private theorem frequently_mul_ge_and_le {f : ℝ≥0 → ℝ} (hf : ∀ M : ℝ, (∃ᶠ t : ℝ≥0 in atTop,
    M ≤ f t) ∧ ∃ᶠ t : ℝ≥0 in atTop, f t ≤ M) {α : ℝ} (hα : α ≠ 0) (M : ℝ) :
    (∃ᶠ t : ℝ≥0 in atTop, M ≤ α * f t) ∧ ∃ᶠ t : ℝ≥0 in atTop, α * f t ≤ M := by
  rcases hα.lt_or_gt with h | h
  · refine ⟨((hf (M / α)).2).mono fun t ht ↦ ?_, ((hf (M / α)).1).mono fun t ht ↦ ?_⟩
    · have := (le_div_iff_of_neg h).1 ht
      linarith
    · have := (div_le_iff_of_neg h).1 ht
      linarith
  · refine ⟨((hf (M / α)).1).mono fun t ht ↦ ?_, ((hf (M / α)).2).mono fun t ht ↦ ?_⟩
    · have := (div_le_iff₀ h).1 ht
      linarith
    · have := (le_div_iff₀ h).1 ht
      linarith

/-- **Geometric Brownian motion tends to infinity when `r > ½α²`** (Øksendal, Example 5.1.1, (i)):
for a real Brownian motion `B` with measurable values and `N_0 > 0` almost surely, the process
`N_t = N_0 exp((r - ½α²) t + α B_t)` tends to `∞` as `t → ∞`, almost surely. -/
theorem tendsto_geometricBrownian_atTop {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t)) {r α : ℝ}
    (hr : α ^ 2 / 2 < r) {N₀ : Ω → ℝ} (hN₀ : ∀ᵐ ω ∂P, 0 < N₀ ω) {N : ℝ≥0 → Ω → ℝ}
    (hN : ∀ t ω, N t ω = N₀ ω * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop atTop := by
  filter_upwards [ae_eventually_abs_le_mul hB hBm, hN₀] with ω hs hpos
  have ha : 0 < r - α ^ 2 / 2 := sub_pos.2 hr
  obtain ⟨e, he, hlt⟩ := exists_pos_mul_abs_le α ((r - α ^ 2 / 2) / 2) (half_pos ha)
  have hexp : Tendsto (fun t : ℝ≥0 ↦ (r - α ^ 2 / 2) / 2 * (t : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (half_pos ha) tendsto_coe_nnreal_atTop
  have h2 : Tendsto (fun t : ℝ≥0 ↦ (r - α ^ 2 / 2) * t + α * B t ω) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hexp
    filter_upwards [hs e he] with t ht
    have h1 : |α * B t ω| ≤ |α| * (e * t) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ht (abs_nonneg α)
    have h3 := mul_le_mul_of_nonneg_right hlt t.coe_nonneg
    linarith [neg_abs_le (α * B t ω)]
  have h4 := (Real.tendsto_exp_atTop.comp h2).const_mul_atTop hpos
  have : (fun t ↦ N t ω) = fun t : ℝ≥0 ↦ N₀ ω * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω) :=
    funext fun t ↦ hN t ω
  rw [this]
  exact h4

/-- **Geometric Brownian motion tends to `0` when `r < ½α²`** (Øksendal, Example 5.1.1, (ii)):
for a real Brownian motion `B` with measurable values and any `N_0`, the process
`N_t = N_0 exp((r - ½α²) t + α B_t)` tends to `0` as `t → ∞`, almost surely. -/
theorem tendsto_geometricBrownian_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t)) {r α : ℝ}
    (hr : r < α ^ 2 / 2) {N₀ : Ω → ℝ} {N : ℝ≥0 → Ω → ℝ}
    (hN : ∀ t ω, N t ω = N₀ ω * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 0) := by
  filter_upwards [ae_eventually_abs_le_mul hB hBm] with ω hs
  have ha : 0 < -(r - α ^ 2 / 2) := by linarith
  obtain ⟨e, he, hlt⟩ := exists_pos_mul_abs_le α (-(r - α ^ 2 / 2) / 2) (half_pos ha)
  have hexp : Tendsto (fun t : ℝ≥0 ↦ (r - α ^ 2 / 2) / 2 * (t : ℝ)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_coe_nnreal_atTop
  have h2 : Tendsto (fun t : ℝ≥0 ↦ (r - α ^ 2 / 2) * t + α * B t ω) atTop atBot := by
    refine tendsto_atBot_mono' _ ?_ hexp
    filter_upwards [hs e he] with t ht
    have h1 : |α * B t ω| ≤ |α| * (e * t) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ht (abs_nonneg α)
    have h3 := mul_le_mul_of_nonneg_right hlt t.coe_nonneg
    linarith [le_abs_self (α * B t ω)]
  have h4 := (Real.tendsto_exp_atBot.comp h2).const_mul (N₀ ω)
  rw [mul_zero] at h4
  have : (fun t ↦ N t ω) = fun t : ℝ≥0 ↦ N₀ ω * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω) :=
    funext fun t ↦ hN t ω
  rw [this]
  exact h4

/-- **Geometric Brownian motion fluctuates when `r = ½α²`** (Øksendal, Example 5.1.1, (iii)): for
a real Brownian motion `B` with measurable values, `α ≠ 0` and `N_0 > 0` almost surely, the process
`N_t = N_0 exp((r - ½α²) t + α B_t)` takes values above every `C` and values below every `c > 0`
at arbitrarily large times, almost surely. -/
theorem frequently_geometricBrownian_ge_and_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    {r α : ℝ} (hr : r = α ^ 2 / 2) (hα : α ≠ 0) {N₀ : Ω → ℝ} (hN₀ : ∀ᵐ ω ∂P, 0 < N₀ ω)
    {N : ℝ≥0 → Ω → ℝ}
    (hN : ∀ t ω, N t ω = N₀ ω * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω)) :
    ∀ᵐ ω ∂P, (∀ C : ℝ, ∃ᶠ t in atTop, C ≤ N t ω) ∧
      ∀ c : ℝ, 0 < c → ∃ᶠ t in atTop, N t ω ≤ c := by
  filter_upwards [ae_frequently_ge_and_le hB hBm, hN₀] with ω hc hpos
  have hN' : ∀ t, N t ω = N₀ ω * Real.exp (α * B t ω) := by
    intro t
    rw [hN, hr, sub_self, zero_mul, zero_add]
  refine ⟨fun C ↦ ((frequently_mul_ge_and_le hc hα (C / N₀ ω)).1).mono fun t ht ↦ ?_,
    fun c hc0 ↦ ((frequently_mul_ge_and_le hc hα (Real.log (c / N₀ ω))).2).mono fun t ht ↦ ?_⟩
  · rw [hN']
    have := Real.add_one_le_exp (α * B t ω)
    have h2 : C / N₀ ω ≤ Real.exp (α * B t ω) := by linarith
    have := (div_le_iff₀ hpos).1 h2
    linarith
  · rw [hN']
    have h2 : Real.exp (α * B t ω) ≤ c / N₀ ω := by
      calc Real.exp (α * B t ω) ≤ Real.exp (Real.log (c / N₀ ω)) := Real.exp_le_exp.2 ht
        _ = c / N₀ ω := Real.exp_log (div_pos hc0 hpos)
    have := (le_div_iff₀ hpos).1 h2
    linarith

end AnalysisBase.Stochastic
