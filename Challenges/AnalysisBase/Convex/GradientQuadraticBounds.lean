/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: quadratic bounds from a monotone or Lipschitz gradient
-/

open Set

namespace AnalysisBase.Convex

section Normed

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Lower quadratic bound from a strongly monotone derivative.** If `Q` is homogeneous of
degree two and `c * Q (z₁ - z₂) ≤ (D z₁ - D z₂) (z₁ - z₂)`, where `D z` is the derivative of `f` at
`z`, then `f x + D x (y - x) + c / 2 * Q (y - x) ≤ f y`. -/
theorem tangent_quad_le_of_strongMonotone {f : G → ℝ} {D : G → StrongDual ℝ G} {c : ℝ}
    {Q : G → ℝ} (hQ : ∀ (s : ℝ) (w : G), 0 ≤ s → Q (s • w) = s ^ 2 * Q w)
    (hD : ∀ z, HasFDerivAt f (D z) z)
    (hmono : ∀ z₁ z₂, c * Q (z₁ - z₂) ≤ (D z₁ - D z₂) (z₁ - z₂)) (x y : G) :
    f x + D x (y - x) + c / 2 * Q (y - x) ≤ f y := by
  sorry

/-- **Descent lemma.** If `D z` is the derivative of `f` at `z` and `z ↦ D z` is `L`-Lipschitz for
the operator norm, then `|f y - f x - D x (y - x)| ≤ L / 2 * ‖y - x‖²`. -/
theorem abs_sub_tangent_le_of_lipschitz {f : G → ℝ} {D : G → StrongDual ℝ G} {L : ℝ}
    (hD : ∀ z, HasFDerivAt f (D z) z) (hlip : ∀ z₁ z₂, ‖D z₁ - D z₂‖ ≤ L * ‖z₁ - z₂‖)
    (x y : G) :
    |f y - f x - D x (y - x)| ≤ L / 2 * ‖y - x‖ ^ 2 := by
  sorry

/-- **Two-point strong convexity inequality from a joint subgradient bound.** Let `Q` be
homogeneous of degree two for all real scalars, and `g z` a linear functional for each `z` with
`f z + g z (w - z) + c / 2 * Q (w - z) ≤ f w`. Then for weights `a, b ≥ 0` with `a + b = 1`,
`f (a • z₁ + b • z₂) + c / 2 * a * b * Q (z₁ - z₂) ≤ a * f z₁ + b * f z₂`. -/
theorem uniform_convex_of_subgradient {f : G → ℝ} {g : G → G →ₗ[ℝ] ℝ} {c : ℝ} {Q : G → ℝ}
    (hQ : ∀ (s : ℝ) (w : G), Q (s • w) = s ^ 2 * Q w)
    (hsub : ∀ z w, f z + g z (w - z) + c / 2 * Q (w - z) ≤ f w)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (z₁ z₂ : G) :
    f (a • z₁ + b • z₂) + c / 2 * a * b * Q (z₁ - z₂) ≤ a * f z₁ + b * f z₂ := by
  sorry

/-- A function with a subgradient field `g`, `f z + g z (w - z) ≤ f w`, is convex. -/
theorem convexOn_of_subgradient {f : G → ℝ} {g : G → G →ₗ[ℝ] ℝ}
    (hsub : ∀ z w, f z + g z (w - z) ≤ f w) : ConvexOn ℝ univ f := by
  sorry

/-- **Strong convexity from a strongly monotone derivative**, in Mathlib's `StrongConvexOn`:
if `D z` is the derivative of `f` at `z` and `c ‖z₁ - z₂‖² ≤ (D z₁ - D z₂) (z₁ - z₂)`, then `f` is
`c`-strongly convex. -/
theorem strongConvexOn_of_strongMonotone_fderiv {f : G → ℝ} {D : G → StrongDual ℝ G} {c : ℝ}
    (hD : ∀ z, HasFDerivAt f (D z) z)
    (hmono : ∀ z₁ z₂, c * ‖z₁ - z₂‖ ^ 2 ≤ (D z₁ - D z₂) (z₁ - z₂)) :
    StrongConvexOn univ c f := by
  sorry

end Normed

section Joint

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Joint lower bound, strongly monotone in the second variable only.** For `L : E × F → ℝ` with
derivative `D z` and `c ‖a₁ - a₂‖² ≤ (D z₁ - D z₂) (z₁ - z₂)` (`a` the second component),
`L z + D z (w - z) + c / 2 * ‖w.2 - z.2‖² ≤ L w`. -/
theorem tangent_quad_le_of_strongMonotone_snd {L : E × F → ℝ} {D : E × F → StrongDual ℝ (E × F)}
    {c : ℝ} (hD : ∀ z, HasFDerivAt L (D z) z)
    (hmono : ∀ z₁ z₂ : E × F, c * ‖z₁.2 - z₂.2‖ ^ 2 ≤ (D z₁ - D z₂) (z₁ - z₂)) (z w : E × F) :
    L z + D z (w - z) + c / 2 * ‖w.2 - z.2‖ ^ 2 ≤ L w := by
  sorry

/-- **Joint strong convexity along segments.** Under the hypotheses of
`tangent_quad_le_of_strongMonotone_snd`, for weights `a, b ≥ 0` with `a + b = 1`,
`L (a • z₁ + b • z₂) + c / 2 * a * b * ‖z₁.2 - z₂.2‖² ≤ a * L z₁ + b * L z₂`. -/
theorem uniform_convex_snd_of_strongMonotone {L : E × F → ℝ} {D : E × F → StrongDual ℝ (E × F)}
    {c : ℝ} (hD : ∀ z, HasFDerivAt L (D z) z)
    (hmono : ∀ z₁ z₂ : E × F, c * ‖z₁.2 - z₂.2‖ ^ 2 ≤ (D z₁ - D z₂) (z₁ - z₂))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (z₁ z₂ : E × F) :
    L (a • z₁ + b • z₂) + c / 2 * a * b * ‖z₁.2 - z₂.2‖ ^ 2 ≤ a * L z₁ + b * L z₂ := by
  sorry

end Joint

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

open scoped InnerProductSpace

/-- **Lower quadratic bound from a strongly monotone gradient.** If `f` has gradient `gf z` at
every `z` and `c ‖z₁ - z₂‖² ≤ ⟪gf z₁ - gf z₂, z₁ - z₂⟫`, then
`f x + ⟪gf x, y - x⟫ + c / 2 * ‖y - x‖² ≤ f y`. -/
theorem tangent_quad_le_of_strongMonotone_gradient {f : E → ℝ} {gf : E → E} {c : ℝ}
    (hgrad : ∀ z, HasGradientAt f (gf z) z)
    (hmono : ∀ z₁ z₂, c * ‖z₁ - z₂‖ ^ 2 ≤ ⟪gf z₁ - gf z₂, z₁ - z₂⟫_ℝ) (x y : E) :
    f x + ⟪gf x, y - x⟫_ℝ + c / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  sorry

/-- A function whose gradient is `c`-strongly monotone is `c`-strongly convex. -/
theorem strongConvexOn_of_strongMonotone_gradient {f : E → ℝ} {gf : E → E} {c : ℝ}
    (hgrad : ∀ z, HasGradientAt f (gf z) z)
    (hmono : ∀ z₁ z₂, c * ‖z₁ - z₂‖ ^ 2 ≤ ⟪gf z₁ - gf z₂, z₁ - z₂⟫_ℝ) :
    StrongConvexOn univ c f := by
  sorry

/-- **Descent lemma.** If `f` has an `L`-Lipschitz gradient `gf`, then
`|f y - f x - ⟪gf x, y - x⟫| ≤ L / 2 * ‖y - x‖²`. -/
theorem abs_sub_inner_le_of_lipschitz_gradient {f : E → ℝ} {gf : E → E} {L : ℝ}
    (hgrad : ∀ z, HasGradientAt f (gf z) z)
    (hlip : ∀ z₁ z₂, ‖gf z₁ - gf z₂‖ ≤ L * ‖z₁ - z₂‖) (x y : E) :
    |f y - f x - ⟪gf x, y - x⟫_ℝ| ≤ L / 2 * ‖y - x‖ ^ 2 := by
  sorry

end Hilbert

end AnalysisBase.Convex
