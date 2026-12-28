/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Global Cauchy–Lipschitz theorem, integral Grönwall inequality, and flow stability

Target statements for `AnalysisBase.TimeSpaces.CauchyLipschitz`:

* `AnalysisBase.TimeSpaces.gronwall_integral_le`
* `AnalysisBase.TimeSpaces.lipschitz_flow_stability`
* `AnalysisBase.TimeSpaces.exists_unique_global_cauchy_lipschitz`
-/

open Set
open scoped NNReal Topology

namespace AnalysisBase.TimeSpaces

/-- **Integral form of Grönwall's inequality.** If a continuous function `φ : ℝ → ℝ` on `[a, b]`
satisfies `φ t ≤ C + L * ∫ s in a..t, φ s` for all `t ∈ [a, b]` with `0 ≤ L`, then
`φ t ≤ C * exp (L * (t - a))` for all `t ∈ [a, b]`. -/
theorem gronwall_integral_le {φ : ℝ → ℝ} {a b C L : ℝ}
    (hL : 0 ≤ L) (hφ : ContinuousOn φ (Icc a b))
    (hbound : ∀ t ∈ Icc a b, φ t ≤ C + L * ∫ s in a..t, φ s) :
    ∀ t ∈ Icc a b, φ t ≤ C * Real.exp (L * (t - a)) := by
  sorry

/-- **Exponential stability of a globally Lipschitz flow.** Any two solutions `u, v` on `[0, +∞)`
of `u'(t) = F(u(t))` for an `L`-Lipschitz vector field `F : E → E` satisfy
`‖u t - v t‖ ≤ exp (L * t) * ‖u 0 - v 0‖` for all `t ∈ [0, +∞)`. -/
theorem lipschitz_flow_stability {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {L : ℝ≥0} (hF : LipschitzWith L F) {u v : ℝ → E}
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (F (u t)) (Ici 0) t)
    (hv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v (F (v t)) (Ici 0) t) :
    ∀ t ∈ Ici (0 : ℝ), ‖u t - v t‖ ≤ Real.exp (L * t) * ‖u 0 - v 0‖ := by
  sorry

/-- **Global Cauchy–Lipschitz–Picard theorem on `[0, +∞)`** (Brezis, Theorem 7.3). For a globally
`L`-Lipschitz vector field `F : E → E` on a real Banach space `E` and any initial datum `u₀ ∈ E`,
there exists a `C¹` solution `u : ℝ → E` on `[0, +∞)` of `u'(t) = F(u(t))`, `u(0) = u₀`, and it is
unique on `[0, +∞)`. -/
theorem exists_unique_global_cauchy_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : E → E} {L : ℝ≥0}
    (hF : LipschitzWith L F) (u₀ : E) :
    ∃ u : ℝ → E, ContDiffOn ℝ 1 u (Ici 0) ∧ u 0 = u₀ ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (F (u t)) (Ici 0) t) ∧
      ∀ v : ℝ → E, v 0 = u₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v (F (v t)) (Ici 0) t) →
        EqOn v u (Ici 0) := by
  sorry

end AnalysisBase.TimeSpaces
