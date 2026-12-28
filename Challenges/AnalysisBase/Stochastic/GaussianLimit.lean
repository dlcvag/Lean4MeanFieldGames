/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Challenge: an `L²` limit of normal random vectors is normal (Øksendal, Theorem A.7)

Target statement for Øksendal, *Stochastic Differential Equations*, Theorem A.7, which the book
uses in Lemmas 6.2.2, 6.2.3 and 6.2.5.

* `AnalysisBase.Stochastic.hasGaussianLaw_of_tendsto_lintegral_sq`: if each `X_k : Ω → ℝⁿ` is
  normal and `E[|X_k - X|²] → 0`, then `X` is normal.

"Normal" is the book's extended sense of Appendix A (the covariance matrix may be singular),
which is Mathlib's `HasGaussianLaw`: every linear functional of `X` is a real Gaussian, possibly
with variance `0`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace AnalysisBase.Stochastic

/-- **An `L²` limit of normal random vectors is normal** (Øksendal, Theorem A.7): if
`X_k : Ω → ℝⁿ` is normal for all `k`, and `X_k → X` in `L²(Ω)`, that is, `X` is a random
variable with `E[|X_k - X|²] → 0` as `k → ∞`, then `X` is normal. -/
theorem hasGaussianLaw_of_tendsto_lintegral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {Xlim : Ω → EuclideanSpace ℝ (Fin n)} (hX : ∀ k, HasGaussianLaw (X k) P)
    (hXlim : AEMeasurable Xlim P)
    (hlim : Tendsto (fun k ↦ ∫⁻ ω, ‖X k ω - Xlim ω‖ₑ ^ 2 ∂P) atTop (𝓝 0)) :
    HasGaussianLaw Xlim P := by
  sorry

end AnalysisBase.Stochastic
