/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Hyperbolic.LaxOleinik

/-!
# Oleinik's One-Sided Jump Estimate (Entropy Condition)

This file formalizes the one-sided jump estimate (entropy condition) for the Lax–Oleinik solution
of the 1D scalar conservation law `u_t + F(u)_x = 0`, following Evans, *Partial Differential
Equations*, second edition (2010), Section 3.4.3, Lemma (printed p. 148; proof p. 149):

* `PDEBase.Hyperbolic.laxOleinik_one_sided_jump_estimate`: under the assumptions of Theorem 1
  (`F` smooth and uniformly convex with `F'' ≥ θ > 0` and `F(0) = 0`, `g` bounded and measurable),
  there exists `C > 0` (explicitly `C = θ⁻¹`) such that for all `t > 0`, `x ∈ ℝ`, and `z > 0`,
  `u(x + z, t) - u(x, t) ≤ (C / t) * z`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace PDEBase.Hyperbolic

/-- **One-sided jump estimate (entropy condition)** (Evans, *Partial Differential Equations*,
2nd ed., Section 3.4.3, Lemma, printed p. 148):

Under the assumptions of Theorem 1 (`F` of class `C²`, uniformly convex with `∀ p, θ ≤ F''(p)`
for `θ > 0` and `F(0) = 0`; `g` measurable and bounded by `M ≥ 0`), there exists `C > 0`
(depending only on `θ`, explicitly `C = θ⁻¹`) such that the Lax–Oleinik function
`u(x, t) = laxOleinikSol F g x t` satisfies
`u(x + z, t) - u(x, t) ≤ (C / t) * z`
for all `t > 0`, `x ∈ ℝ`, and `z > 0`. -/
theorem laxOleinik_one_sided_jump_estimate {F g : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (_hF0 : F 0 = 0)
    {θ : ℝ} (hθ : 0 < θ) (hF_conv : ∀ p : ℝ, θ ≤ deriv (deriv F) p)
    (hg_meas : AEStronglyMeasurable g volume) {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ x, |g x| ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 0 < t → ∀ (x : ℝ) {z : ℝ}, 0 < z →
      laxOleinikSol F g (x + z) t - laxOleinikSol F g x t ≤ C / t * z := by
  refine ⟨θ⁻¹, inv_pos.mpr hθ, fun {t} ht x {z} hz => ?_⟩
  have hmono_y : laxOleinikMinimizer F g x t ≤ laxOleinikMinimizer F g (x + z) t :=
    laxOleinikMinimizer_monotone hF hθ hF_conv hg_meas hM hg_bdd ht (by linarith)
  have harg_le : (x + z - laxOleinikMinimizer F g (x + z) t) / t ≤
      (x - laxOleinikMinimizer F g x t) / t + z / t := by
    have hnum : x + z - laxOleinikMinimizer F g (x + z) t ≤
        x - laxOleinikMinimizer F g x t + z := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum ht.le
    simpa [add_div] using hdiv
  have hG_mono : Function.invFun (deriv F) ((x + z - laxOleinikMinimizer F g (x + z) t) / t) ≤
      Function.invFun (deriv F) ((x - laxOleinikMinimizer F g x t) / t + z / t) :=
    (invFun_deriv_F_strictMono hF hθ hF_conv).monotone harg_le
  have hG_lip : Function.invFun (deriv F) ((x - laxOleinikMinimizer F g x t) / t + z / t) -
      Function.invFun (deriv F) ((x - laxOleinikMinimizer F g x t) / t) ≤
      θ⁻¹ * (z / t) := by
    have h1 := invFun_deriv_F_sub_le hF hθ hF_conv
      (v₁ := (x - laxOleinikMinimizer F g x t) / t)
      (v₂ := (x - laxOleinikMinimizer F g x t) / t + z / t)
      (by linarith [div_pos hz ht])
    simpa [add_sub_cancel_left] using h1
  unfold laxOleinikSol
  have hrew : θ⁻¹ * (z / t) = θ⁻¹ / t * z := by ring
  linarith

end PDEBase.Hyperbolic
