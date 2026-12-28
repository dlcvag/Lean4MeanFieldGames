/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Sobolev and Poincaré inequalities for compactly supported $C^1$ functions

The four targets use Lebesgue measure on `EuclideanSpace ℝ (Fin n)` and the operator norm
of the Fréchet derivative. For the bounded-domain targets, the topological support lies in
the bounded open set and both norms use its restricted Lebesgue measure.
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter Function Finset Module
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Sobolev

/-- **Gagliardo–Nirenberg–Sobolev inequality.** For `1 ≤ p < n`, the Sobolev conjugate norm
of every compactly supported `C¹` function is bounded by a constant times its derivative norm. -/
theorem gagliardo_nirenberg_sobolev_c1 {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpn : p < n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 1 u → HasCompactSupport u →
        eLpNorm u (n * p / (n - p)) volume ≤
          ENNReal.ofReal C * eLpNorm (fderiv ℝ u) p volume := by
  sorry

/-- **Sobolev inequality with support in a bounded open set.** For `1 ≤ p < n` and
`1 ≤ q ≤ n * p / (n - p)`, one constant bounds the `L^q` norm by the `L^p` derivative norm
for all `C¹` functions with compact topological support in the set. -/
theorem sobolev_bounded_support_c1 {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpn : p < n)
    (hq : 1 ≤ q) (hq_le : q ≤ n * p / (n - p)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
        ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ U →
        eLpNorm u q (volume.restrict U) ≤
          ENNReal.ofReal C * eLpNorm (fderiv ℝ u) p (volume.restrict U) := by
  sorry

/-- **Interpolated Sobolev inequality.** For `1 ≤ p < n` and `p ≤ q ≤ n * p / (n - p)`,
the `L^q` norm is bounded by a constant times the sum of the `L^p` function and derivative
norms for every compactly supported `C¹` function. -/
theorem sobolev_interpolated_c1 {n : ℕ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpn : p < n)
    (hpq : p ≤ q) (hq_le : q ≤ n * p / (n - p)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 1 u → HasCompactSupport u →
        eLpNorm u q volume ≤
          ENNReal.ofReal C * (eLpNorm u p volume + eLpNorm (fderiv ℝ u) p volume) := by
  sorry

/-- **Poincaré inequality with support in a bounded open set.** In positive dimension and
for `1 ≤ p ≤ ∞`, one constant bounds the `L^p` norm by the `L^p` derivative norm for all
`C¹` functions with compact topological support in the set. -/
theorem poincare_bounded_support_c1 {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
        ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ U →
        eLpNorm u p (volume.restrict U) ≤
          ENNReal.ofReal C * eLpNorm (fderiv ℝ u) p (volume.restrict U) := by
  sorry

end AnalysisBase.Sobolev
