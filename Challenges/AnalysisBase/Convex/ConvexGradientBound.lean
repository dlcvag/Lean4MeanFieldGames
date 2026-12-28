/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Local gradient bound and second-derivative positivity for convex functions

Target statements for `AnalysisBase.Convex.ConvexGradientBound`:

* `AnalysisBase.Convex.exists_const_lipschitzOnWith_average_of_convexOn`
* `AnalysisBase.Convex.exists_const_norm_fderiv_le_average_of_convexOn`
* `AnalysisBase.Convex.sndFDeriv_symm_and_nonneg_of_convexOn`
-/

namespace AnalysisBase.Convex

open MeasureTheory Metric Set Filter
open scoped Topology NNReal

/-- **Local Lipschitz gradient estimate for convex functions** (Evans and Gariepy 2015,
Theorem 6.7(ii), second inequality, Lipschitz form, p. 267): there is a constant `C ≥ 0`,
depending only on `n`, such that every convex function `f : ℝⁿ → ℝ` is Lipschitz on `B(x, r / 2)`
with Lipschitz constant `(C / r) ⨍_{B(x, r)} |f| dy` for every `x ∈ ℝⁿ` and `r > 0`. -/
theorem exists_const_lipschitzOnWith_average_of_convexOn (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ConvexOn ℝ univ f →
      ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
        LipschitzOnWith (Real.toNNReal ((C / r) * ⨍ y in closedBall x r, |f y|)) f
          (closedBall x (r / 2)) := by
  sorry

/-- **Pointwise Fréchet derivative bound for convex functions** (Evans and Gariepy 2015,
Theorem 6.7(ii), second inequality, derivative form, p. 267): there is a constant `C ≥ 0`,
depending only on `n`, such that for every convex function `f : ℝⁿ → ℝ`, every `x ∈ ℝⁿ`, every
`r > 0`, and every `z ∈ B(x, r / 2)` at which `f` is Fréchet differentiable with derivative `f'`,
`‖f'‖ ≤ (C / r) ⨍_{B(x, r)} |f| dy`. -/
theorem exists_const_norm_fderiv_le_average_of_convexOn (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ConvexOn ℝ univ f →
      ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
        ∀ z ∈ closedBall x (r / 2),
          ∀ f' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, HasFDerivAt f f' z →
            ‖f'‖ ≤ (C / r) * ⨍ y in closedBall x r, |f y| := by
  sorry

/-- **Symmetry and positive semidefiniteness of the Hessian of a `C²` convex function**
(Evans and Gariepy 2015, Theorem 6.7(iii), p. 267): if `f : ℝⁿ → ℝ` is convex and `C²`
(`ContDiff ℝ 2 f`), then at every `x ∈ ℝⁿ` its second Fréchet derivative
`fderiv ℝ (fderiv ℝ f) x` is symmetric and nonnegative definite (`0 ≤ D²f(x)(v, v)` for all
`v ∈ ℝⁿ`). -/
theorem sndFDeriv_symm_and_nonneg_of_convexOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ univ f) (hsmooth : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∀ v w : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v) ∧
    (∀ v : EuclideanSpace ℝ (Fin n), 0 ≤ fderiv ℝ (fderiv ℝ f) x v v) := by
  sorry

end AnalysisBase.Convex
