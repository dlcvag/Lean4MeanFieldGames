/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.ClarksonSecond

/-!
# The Radon–Riesz Property of Uniformly Convex Spaces

In a uniformly convex real normed space, weak convergence together with asymptotic upper
semicontinuity of the norms (`limsup ‖u n‖ ≤ ‖x‖`, expressed eventually for every `ε > 0`) implies
strong convergence in norm (Brezis, Proposition 3.32). Combining this with the uniform convexity of
`Lᵖ` for `1 < p < ∞` (`AnalysisBase.Lp.uniformConvexSpace_lp`) yields the Radon–Riesz property in
`Lᵖ`.

## Main results

* `AnalysisBase.FunctionalAnalysis.tendsto_of_weakly_tendsto_of_norm_le`: the Radon–Riesz property
  in a uniformly convex real normed space.
* `AnalysisBase.FunctionalAnalysis.Lp_tendsto_of_weakly_tendsto_of_norm_tendsto`: the Radon–Riesz
  property in `Lp ℝ p μ` for `1 < p < ∞`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnalysisBase.FunctionalAnalysis

/-- **The Radon–Riesz property.** In a uniformly convex space, a weakly convergent sequence whose
norms are eventually at most the norm of the limit, up to any `ε > 0`, converges in norm. -/
theorem tendsto_of_weakly_tendsto_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {u : ℕ → E} {x : E}
    (hweak : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x)))
    (hnorm : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ‖u n‖ ≤ ‖x‖ + ε) :
    Tendsto u atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [← eventually_atTop]
  rcases eq_or_ne x 0 with rfl | hx_ne
  · filter_upwards [hnorm (ε / 2) (half_pos hε)] with n hn
    rw [dist_zero_right]
    rw [norm_zero, zero_add] at hn
    exact hn.trans_lt (half_lt_self hε)
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    obtain ⟨f, hf_norm, hfx⟩ := exists_dual_vector ℝ x hx_pos.ne'
    have hfx_real : f x = ‖x‖ := by simpa using hfx
    obtain ⟨δ, hδ_pos, h_uc⟩ :=
      exists_forall_closed_ball_dist_add_le_two_sub E (div_pos hε (mul_pos two_pos hx_pos))
    let η : ℝ := min ‖x‖ (δ * ‖x‖ / 4)
    have hη_pos : 0 < η := lt_min hx_pos (by positivity)
    have hη_le_x : η ≤ ‖x‖ := min_le_left _ _
    have hη_le_δ : η ≤ δ * ‖x‖ / 4 := min_le_right _ _
    let r : ℝ := ‖x‖ + η
    have hr_pos : 0 < r := add_pos hx_pos hη_pos
    have hr_le_two_x : r ≤ 2 * ‖x‖ := by dsimp [r]; linarith
    have h_f_tendsto : Tendsto (fun n => f (u n) + f x) atTop (𝓝 (2 * ‖x‖)) := by
      have h_eq : f x + f x = 2 * ‖x‖ := by linarith
      exact h_eq ▸ (hweak f).add (tendsto_const_nhds (x := f x))
    have h_f_ev : ∀ᶠ n in atTop, 2 * ‖x‖ - δ * ‖x‖ / 2 < f (u n) + f x :=
      h_f_tendsto.eventually (Ioi_mem_nhds (by linarith [mul_pos hδ_pos hx_pos]))
    filter_upwards [hnorm η hη_pos, h_f_ev] with n hn_norm hn_f
    rw [dist_eq_norm]
    by_contra! h_ge
    have ha_norm : ‖r⁻¹ • u n‖ ≤ 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      exact (inv_mul_le_iff₀ hr_pos).mpr (by linarith)
    have hb_norm : ‖r⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      exact (inv_mul_le_iff₀ hr_pos).mpr (by dsimp [r]; linarith)
    have hab_diff : ε / (2 * ‖x‖) ≤ ‖r⁻¹ • u n - r⁻¹ • x‖ := by
      rw [← smul_sub, norm_smul_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      calc ε / (2 * ‖x‖)
          ≤ ε / r := div_le_div_of_nonneg_left hε.le hr_pos hr_le_two_x
        _ = r⁻¹ * ε := div_eq_inv_mul ε r
        _ ≤ r⁻¹ * ‖u n - x‖ := mul_le_mul_of_nonneg_left h_ge (inv_nonneg.mpr hr_pos.le)
    have hab_sum : ‖r⁻¹ • u n + r⁻¹ • x‖ ≤ 2 - δ := h_uc ha_norm hb_norm hab_diff
    have h_sum_le : ‖u n + x‖ ≤ r * (2 - δ) := by
      rw [← smul_add, norm_smul_of_nonneg (inv_nonneg.mpr hr_pos.le)] at hab_sum
      exact (inv_mul_le_iff₀ hr_pos).mp hab_sum
    have h_f_le : f (u n) + f x ≤ ‖u n + x‖ := by
      calc f (u n) + f x = f (u n + x) := (map_add f (u n) x).symm
        _ ≤ ‖f (u n + x)‖ := le_abs_self _
        _ ≤ ‖f‖ * ‖u n + x‖ := f.le_opNorm (u n + x)
        _ = ‖u n + x‖ := by rw [hf_norm, one_mul]
    have h_δ_r : ‖x‖ * δ ≤ r * δ :=
      mul_le_mul_of_nonneg_right (by dsimp [r]; linarith) hδ_pos.le
    dsimp [r] at h_sum_le h_δ_r
    linarith

/-- **The Radon–Riesz property in `Lᵖ`.** For `1 < p < ∞`, a weakly convergent sequence in `Lᵖ`
whose norms converge to the norm of the limit converges in `Lᵖ`. -/
theorem Lp_tendsto_of_weakly_tendsto_of_norm_tendsto {α : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {u : ℕ → Lp ℝ p μ} {u₀ : Lp ℝ p μ}
    (hweak : ∀ g : StrongDual ℝ (Lp ℝ p μ), Tendsto (fun n => g (u n)) atTop (𝓝 (g u₀)))
    (hnorm : Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖u₀‖)) :
    Tendsto u atTop (𝓝 u₀) := by
  have : UniformConvexSpace (Lp ℝ p μ) := AnalysisBase.Lp.uniformConvexSpace_lp hp hp_top
  refine tendsto_of_weakly_tendsto_of_norm_le hweak fun ε hε => ?_
  exact hnorm.eventually (Iic_mem_nhds (lt_add_of_pos_right ‖u₀‖ hε))

end AnalysisBase.FunctionalAnalysis
