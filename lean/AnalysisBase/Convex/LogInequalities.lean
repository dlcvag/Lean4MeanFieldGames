/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Elementary logarithmic inequalities

Two inequalities behind the entropy and Fisher-information estimates for mean field games with
a logarithmic coupling.

* `AnalysisBase.Convex.four_mul_sq_sqrt_sub_le`: `4 (√a - √b)² ≤ (a - b) (log a - log b)` for
  `a, b > 0`.
* `AnalysisBase.Convex.abs_log_sub_le_div_min`: `|log a - log b| ≤ |a - b| / min a b` for
  `a, b > 0`.

The proofs are adapted from the author's own formalization of a weak-strong uniqueness paper for
mean field games. They use Mathlib only.
-/

open Set

namespace AnalysisBase.Convex

private lemma two_sub_div_add_le_log {t : ℝ} (ht : 1 ≤ t) :
    2 * (t - 1) / (t + 1) ≤ Real.log t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  let g : ℝ → ℝ := fun s ↦ Real.log s - 2 * (s - 1) / (s + 1)
  have hg_cont : ContinuousOn g (Icc 1 t) := by
    have hlog : ContinuousOn Real.log (Icc 1 t) :=
      continuousOn_id.log fun s hs ↦ (zero_lt_one.trans_le hs.1).ne'
    refine hlog.sub ?_
    exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
      (continuousOn_id.add continuousOn_const) fun s hs ↦ by linarith [hs.1]
  have hg_deriv : ∀ s ∈ Ioo 1 t,
      HasDerivAt g ((s - 1) ^ 2 / (s * (s + 1) ^ 2)) s := fun s hs ↦ by
    have hs0 : 0 < s := zero_lt_one.trans hs.1
    have hs1 : s + 1 ≠ 0 := by linarith
    have hd_log : HasDerivAt Real.log (s⁻¹) s := Real.hasDerivAt_log hs0.ne'
    have hd_num : HasDerivAt (fun x : ℝ ↦ 2 * (x - 1)) 2 s := by
      simpa using ((hasDerivAt_id s).sub_const 1).const_mul 2
    have hd_den : HasDerivAt (fun x : ℝ ↦ x + 1) 1 s := by
      simpa using (hasDerivAt_id s).add_const 1
    have hsub := hd_log.sub (hd_num.div hd_den hs1)
    convert hsub using 1
    field_simp [hs0.ne', hs1]
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt hg_cont hg_deriv
  have hc0 : 0 < c := zero_lt_one.trans hc.1
  have hc_nn : 0 ≤ (c - 1) ^ 2 / (c * (c + 1) ^ 2) := by positivity
  have hgt : 0 ≤ (g t - g 1) / (t - 1) := hslope ▸ hc_nn
  have hgt0 : 0 ≤ g t - g 1 := by
    rw [← div_mul_cancel₀ (g t - g 1) (sub_pos.mpr hlt).ne']
    exact mul_nonneg hgt (sub_pos.mpr hlt).le
  have hg1 : g 1 = 0 := by simp [g]
  have hgte : 0 ≤ g t := by linarith [hgt0, hg1]
  dsimp only [g] at hgte
  linarith

/-- Elementary logarithmic monotonicity bound:
`4 * (√a - √b)^2 ≤ (a - b) * (log a - log b)` for all `a, b > 0`. -/
theorem four_mul_sq_sqrt_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4 * (Real.sqrt a - Real.sqrt b) ^ 2 ≤ (a - b) * (Real.log a - Real.log b) := by
  suffices h : ∀ {x y : ℝ}, 0 < y → y ≤ x →
      4 * (Real.sqrt x - Real.sqrt y) ^ 2 ≤ (x - y) * (Real.log x - Real.log y) by
    rcases le_total b a with hba | hab
    · exact h hb hba
    · have := h ha hab
      calc 4 * (Real.sqrt a - Real.sqrt b) ^ 2
          = 4 * (Real.sqrt b - Real.sqrt a) ^ 2 := by ring
        _ ≤ (b - a) * (Real.log b - Real.log a) := this
        _ = (a - b) * (Real.log a - Real.log b) := by ring
  intro x y hy hyx
  let t : ℝ := Real.sqrt (x / y)
  have ht1 : 1 ≤ t := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((one_le_div hy).mpr hyx)
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hlog_bd := two_sub_div_add_le_log ht1
  have htp1 : 0 < t + 1 := by positivity
  have hmul : 2 * (t - 1) ≤ (t + 1) * Real.log t := by
    have hlog' := (div_le_iff₀ htp1).mp hlog_bd
    linarith
  have htm1 : 0 ≤ t - 1 := sub_nonneg.mpr ht1
  have hsq : 4 * (t - 1) ^ 2 ≤ (t ^ 2 - 1) * (2 * Real.log t) := by
    have h1 : 2 * (t - 1) * (2 * (t - 1)) ≤ (t + 1) * Real.log t * (2 * (t - 1)) :=
      mul_le_mul_of_nonneg_right hmul (by positivity)
    linarith [h1]
  have ht2 : t ^ 2 = x / y := Real.sq_sqrt (div_nonneg (hy.le.trans hyx) hy.le)
  have h2log : 2 * Real.log t = Real.log (x / y) := by
    rw [← ht2, Real.log_pow]; norm_num
  rw [ht2, h2log, Real.log_div (hy.trans_le hyx).ne' hy.ne'] at hsq
  have hscale := mul_le_mul_of_nonneg_right hsq hy.le
  have hlhs : 4 * (t - 1) ^ 2 * y = 4 * (Real.sqrt x - Real.sqrt y) ^ 2 := by
    have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    have hrt : t * Real.sqrt y = Real.sqrt x := by
      dsimp only [t]
      rw [← Real.sqrt_mul (div_nonneg (hy.le.trans hyx) hy.le), div_mul_cancel₀ _ hy.ne']
    calc 4 * (t - 1) ^ 2 * y = 4 * (t - 1) ^ 2 * Real.sqrt y ^ 2 := by rw [hsqy]
      _ = 4 * (t * Real.sqrt y - Real.sqrt y) ^ 2 := by ring
      _ = 4 * (Real.sqrt x - Real.sqrt y) ^ 2 := by rw [hrt]
  have hrhs : (x / y - 1) * (Real.log x - Real.log y) * y =
      (x - y) * (Real.log x - Real.log y) := by
    field_simp [hy.ne']
  linarith

/-- Quantitative Lipschitz bound on `log`: `|log a - log b| ≤ |a - b| / min a b` for `a, b > 0`. -/
theorem abs_log_sub_le_div_min {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ |a - b| / min a b := by
  suffices h : ∀ {x y : ℝ}, 0 < y → y ≤ x →
      |Real.log x - Real.log y| ≤ |x - y| / min x y by
    rcases le_total b a with hba | hab
    · exact h hb hba
    · rw [abs_sub_comm (Real.log a), abs_sub_comm a b, min_comm a b]
      exact h ha hab
  intro x y hy hyx
  have hx : 0 < x := hy.trans_le hyx
  rw [min_eq_right hyx, abs_of_nonneg (sub_nonneg.mpr hyx),
    abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy hyx)),
    ← Real.log_div hx.ne' hy.ne']
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  calc Real.log (x / y) ≤ x / y - 1 := h1
    _ = (x - y) / y := by field_simp [hy.ne']

end AnalysisBase.Convex
