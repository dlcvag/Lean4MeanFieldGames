/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Potential estimate on balls for $C^1$ functions
-/

namespace AnalysisBase.Sobolev

open MeasureTheory

/-- **Potential estimate on balls for $C^1$ functions** (Evans–Gariepy, Lemma 4.1, p. 164): for
each `1 ≤ p < ∞`, there exists a constant `C > 0`, depending only on `n` and `p`, such that
`∫_{B(x, r)} |f(y) - f(z)|^p dy ≤ C r^{n + p - 1} ∫_{B(x, r)} |Df(y)|^p |y - z|^{1 - n} dy`
for every closed ball `B(x, r) ⊂ ℝ^n` (`r > 0`), every `z ∈ B(x, r)`, and every `f` of class `C^1`
on `B(x, r)`. -/
theorem ball_potential_estimate_c1 (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
        ∀ {z : EuclideanSpace ℝ (Fin n)}, z ∈ Metric.closedBall x r →
          ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ},
            (∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ 1 f y) →
            ∫ y in Metric.closedBall x r, |f y - f z| ^ p ≤
              C * r ^ ((n : ℝ) + p - 1) *
                ∫ y in Metric.closedBall x r,
                  ‖fderiv ℝ f y‖ ^ p * ‖y - z‖ ^ (1 - (n : ℝ)) := by
  sorry

end AnalysisBase.Sobolev
