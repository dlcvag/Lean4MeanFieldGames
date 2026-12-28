/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: the perspective of a convex function of one variable

Targets from `AnalysisBase.Convex.Perspective` for the scalar perspective
`G(j, m) = m * L(j / m)` on `ℝ × (0, ∞)`, used in Almadeh, Bakaryan, Gomes and Üçer, *Ranking
Mean-Field Planning Games* (`almadehRankingMeanFieldPlanning2026`, Section 2.1). Each statement is
the proved one, with `sorry` for its proof.
-/

open Set

namespace AnalysisBase.Convex

/-- **Remark 2.1, item 2 (`eq:pers-derivatives`)**: Fréchet derivative and partial derivatives
of `(j, m) ↦ m * L(j / m)` at a point with `0 < m`. -/
theorem hasFDerivAt_perspective
    {L L' : ℝ → ℝ} {j m : ℝ} (hm : 0 < m)
    (hL' : HasDerivAt L (L' (j / m)) (j / m)) :
    HasFDerivAt (fun p : ℝ × ℝ => p.2 * L (p.1 / p.2))
      (L' (j / m) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(L' (j / m)) * (j / m) + L (j / m)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (j, m) ∧
      HasDerivAt (fun j' : ℝ => m * L (j' / m)) (L' (j / m)) j ∧
      HasDerivAt (fun m' : ℝ => m' * L (j / m'))
        (-(L' (j / m)) * (j / m) + L (j / m)) m := by
  sorry

/-- **Euler's identity** for the perspective: `G_j j + G_m m = G` when `0 < m`. -/
theorem perspective_euler
    (L L' : ℝ → ℝ) (j : ℝ) {m : ℝ} (hm : 0 < m) :
    L' (j / m) * j + (-(L' (j / m)) * (j / m) + L (j / m)) * m = m * L (j / m) := by
  sorry

/-- **Lemma 2.2 (`lem:pers-mu`)**: the linear supporting inequality for the perspective of a
convex function. -/
theorem perspective_tangent_le
    {L L' : ℝ → ℝ} (hL : ConvexOn ℝ univ L)
    {j m : ℝ} (j₀ : ℝ) {m₀ : ℝ} (hm : 0 < m) (hm₀ : 0 < m₀)
    (hL' : HasDerivAt L (L' (j / m)) (j / m)) :
    L' (j / m) * j₀ + (-(L' (j / m)) * (j / m) + L (j / m)) * m₀ ≤
      m₀ * L (j₀ / m₀) := by
  sorry

/-- **Equality case of Lemma 2.2** under strict convexity (addition). -/
theorem perspective_tangent_eq_iff
    {L L' : ℝ → ℝ} (hL : StrictConvexOn ℝ univ L)
    {j m j₀ m₀ : ℝ} (hm : 0 < m) (hm₀ : 0 < m₀)
    (hL' : HasDerivAt L (L' (j / m)) (j / m)) :
    L' (j / m) * j₀ + (-(L' (j / m)) * (j / m) + L (j / m)) * m₀ =
        m₀ * L (j₀ / m₀) ↔
      j / m = j₀ / m₀ := by
  sorry

/-- **Remark 2.1, end**: joint convexity of the perspective on `ℝ × (0, ∞)`. -/
theorem convexOn_perspective
    {L : ℝ → ℝ} (hL : ConvexOn ℝ univ L) :
    ConvexOn ℝ (univ ×ˢ Ioi (0 : ℝ)) (fun p : ℝ × ℝ => p.2 * L (p.1 / p.2)) := by
  sorry

/-- **Monotonicity of the perspective gradient** (proof of Theorem 1.2 and Proposition 3.14). -/
theorem perspective_monotone_nonneg
    {L L' : ℝ → ℝ} (hL : ConvexOn ℝ univ L)
    {j₁ m₁ j₂ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hL'₁ : HasDerivAt L (L' (j₁ / m₁)) (j₁ / m₁))
    (hL'₂ : HasDerivAt L (L' (j₂ / m₂)) (j₂ / m₂)) :
    0 ≤ (L' (j₁ / m₁) - L' (j₂ / m₂)) * (j₁ - j₂) +
      ((-(L' (j₁ / m₁)) * (j₁ / m₁) + L (j₁ / m₁)) -
        (-(L' (j₂ / m₂)) * (j₂ / m₂) + L (j₂ / m₂))) * (m₁ - m₂) := by
  sorry

/-- **Equality case of the gradient monotonicity** under strict convexity (proof of
Theorem 1.2). -/
theorem perspective_monotone_eq_zero_iff
    {L L' : ℝ → ℝ} (hL : StrictConvexOn ℝ univ L)
    {j₁ m₁ j₂ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hL'₁ : HasDerivAt L (L' (j₁ / m₁)) (j₁ / m₁))
    (hL'₂ : HasDerivAt L (L' (j₂ / m₂)) (j₂ / m₂)) :
    (L' (j₁ / m₁) - L' (j₂ / m₂)) * (j₁ - j₂) +
        ((-(L' (j₁ / m₁)) * (j₁ / m₁) + L (j₁ / m₁)) -
          (-(L' (j₂ / m₂)) * (j₂ / m₂) + L (j₂ / m₂))) * (m₁ - m₂) = 0 ↔
      j₁ / m₁ = j₂ / m₂ := by
  sorry

/-- **`gen_pers_func`, `non-sing pers func`**: the perspective as a Legendre transform in the
momentum, for positive density, when the defining supremum is attained. -/
theorem perspective_legendre_eq
    {L h : ℝ → ℝ} {j m : ℝ} (hm : 0 < m)
    (hL : L (j / m) = ⨆ p : ℝ, (-((j / m) * p) - h p))
    (hatt : ∃ p₀ : ℝ, ∀ p : ℝ, -((j / m) * p) - h p ≤ -((j / m) * p₀) - h p₀) :
    (∃ p₀ : ℝ, -(j * p₀) - m * h p₀ = m * L (j / m) ∧
      ∀ p : ℝ, -(j * p) - m * h p ≤ m * L (j / m)) ∧
      (⨆ p : ℝ, (-(j * p) - m * h p)) = m * L (j / m) := by
  sorry

end AnalysisBase.Convex
