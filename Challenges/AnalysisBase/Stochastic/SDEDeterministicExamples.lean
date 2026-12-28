/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Challenge: why the conditions of the existence and uniqueness theorem are needed

Target statements for the Remarks after Theorem 5.2.1 in Øksendal, *Stochastic Differential
Equations*, pp. 70–71: two deterministic equations (`σ = 0`) show that the growth condition (5.2.1)
and the Lipschitz condition (5.2.2) are natural.

* (5.2.6) `dX_t/dt = X_t²`, `X_0 = 1`: `b(x) = x²` does not satisfy (5.2.1); `X_t = 1/(1 - t)`
  solves the equation for `0 ≤ t < 1`, and it is the only solution, so that no solution exists on
  `[0, T]` once `T ≥ 1`: there is no global solution. A solution on `[0, T]` is a function
  continuous on `[0, T]` with right derivative `X_t²` at each `t ∈ [0, T)`, the weakest of the usual
  readings of `dX_t/dt = X_t²` there (a solution of the integral equation (5.2.3) with `σ = 0` is
  one).
* (5.2.7) `dX_t/dt = 3 X_t^{2/3}`, `X_0 = 0`: `b(x) = 3 x^{2/3}` does not satisfy (5.2.2) at
  `x = 0`; for every `a > 0`, `X_t = 0` for `t ≤ a` and `X_t = (t - a)³` for `t > a` solves the
  equation, and these solutions differ. For real `x`, `x^{2/3}` is the square of the real cube root,
  `|x|^{2/3}`, written `|x| ^ (2 / 3 : ℝ)`.

* `AnalysisBase.Stochastic.not_exists_abs_sq_le_mul_one_add_abs`
* `AnalysisBase.Stochastic.hasDerivAt_one_div_one_sub`
* `AnalysisBase.Stochastic.lt_one_and_eq_one_div_one_sub`
* `AnalysisBase.Stochastic.not_exists_abs_rpow_two_thirds_sub_le`
* `AnalysisBase.Stochastic.hasDerivAt_ite_sub_pow_three`
* `AnalysisBase.Stochastic.injOn_ite_sub_pow_three`
-/

open Set

namespace AnalysisBase.Stochastic

/-- **`b(x) = x²` does not satisfy the growth condition (5.2.1)** (Øksendal, Remarks after
Theorem 5.2.1, a)): there is no `C` with `|x²| ≤ C (1 + |x|)` for all real `x`. -/
theorem not_exists_abs_sq_le_mul_one_add_abs :
    ¬ ∃ C : ℝ, ∀ x : ℝ, |x ^ 2| ≤ C * (1 + |x|) := by
  sorry

/-- **`X_t = 1/(1 - t)` solves `dX_t/dt = X_t²`, `X_0 = 1`, for `t < 1`** (Øksendal, (5.2.6)). -/
theorem hasDerivAt_one_div_one_sub :
    (fun t : ℝ ↦ 1 / (1 - t)) 0 = 1 ∧
      ∀ t : ℝ, t < 1 → HasDerivAt (fun s : ℝ ↦ 1 / (1 - s)) ((1 / (1 - t)) ^ 2) t := by
  sorry

/-- **The solution of `dX_t/dt = X_t²`, `X_0 = 1`, is `1/(1 - t)`, and it explodes at `t = 1`**
(Øksendal, (5.2.6)): a function continuous on `[0, T]`, with `X_0 = 1` and right derivative `X_t²`
at each `t ∈ [0, T)`, has `T < 1` and `X_t = 1/(1 - t)` on `[0, T]`. So the equation has no global
solution. -/
theorem lt_one_and_eq_one_div_one_sub {X : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn X (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt X (X t ^ 2) (Ici t) t) (h0 : X 0 = 1) :
    T < 1 ∧ ∀ t ∈ Icc 0 T, X t = 1 / (1 - t) := by
  sorry

/-- **`b(x) = 3 x^{2/3}` does not satisfy the Lipschitz condition (5.2.2) at `x = 0`** (Øksendal,
Remarks after Theorem 5.2.1, b)): there is no `D` with `|b(x) - b(0)| ≤ D |x - 0|` for all real
`x`. -/
theorem not_exists_abs_rpow_two_thirds_sub_le :
    ¬ ∃ D : ℝ, ∀ x : ℝ,
      |3 * |x| ^ (2 / 3 : ℝ) - 3 * |(0 : ℝ)| ^ (2 / 3 : ℝ)| ≤ D * |x - 0| := by
  sorry

/-- **`dX_t/dt = 3 X_t^{2/3}`, `X_0 = 0`, has a solution for each `a > 0`** (Øksendal, (5.2.7)):
`X_t = 0` for `t ≤ a` and `X_t = (t - a)³` for `t > a`. -/
theorem hasDerivAt_ite_sub_pow_three {a : ℝ} (ha : 0 < a) :
    (fun t : ℝ ↦ if t ≤ a then 0 else (t - a) ^ 3) 0 = 0 ∧
      ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ if s ≤ a then 0 else (s - a) ^ 3)
        (3 * |(if t ≤ a then 0 else (t - a) ^ 3 : ℝ)| ^ (2 / 3 : ℝ)) t := by
  sorry

/-- **`dX_t/dt = 3 X_t^{2/3}`, `X_0 = 0`, has more than one solution** (Øksendal, (5.2.7)): the
solutions of `hasDerivAt_ite_sub_pow_three` for different `a > 0` are different functions. -/
theorem injOn_ite_sub_pow_three :
    InjOn (fun a : ℝ ↦ fun t : ℝ ↦ if t ≤ a then (0 : ℝ) else (t - a) ^ 3) (Ioi 0) := by
  sorry

end AnalysisBase.Stochastic
