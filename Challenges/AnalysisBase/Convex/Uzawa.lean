/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenges: Uzawa and Arrow–Hurwicz Algorithms

Target statements for Chapter VII, Section 1 of Ekeland and Témam, *Convex Analysis and
Variational Problems* (1999, pp. 186–193): Lemma VII.1.1, Proposition VII.1.1, and
Proposition VII.1.2.
-/

open Filter Topology Set
open scoped RealInnerProductSpace

namespace AnalysisBase.Convex

/-- **Lemma VII.1.1** (Ekeland and Témam 1999, Chapter VII, Section 1.1, p. 187): strong
monotonicity of a Gâteaux derivative on a convex set implies strict convexity, lower
semicontinuity, a quadratic lower bound, and coercivity. -/
theorem strictConvexOn_lsc_coercive_of_strongly_monotone_deriv {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Set V} (hA_conv : Convex ℝ A) {J : V → ℝ} {J' : V → StrongDual ℝ V}
    (hJ_deriv : ∀ u ∈ A, ∀ w, HasDerivAt (fun t : ℝ => J (u + t • w)) (J' u w) 0)
    {α : ℝ} (hα : 0 < α)
    (hJ_mono : ∀ u ∈ A, ∀ v ∈ A, α * ‖u - v‖ ^ 2 ≤ (J' u - J' v) (u - v)) :
    StrictConvexOn ℝ A J ∧
      LowerSemicontinuousOn J A ∧
      (∀ u ∈ A, ∀ v ∈ A, J v + J' v (u - v) + (α / 2) * ‖u - v‖ ^ 2 ≤ J u) ∧
      (∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → M < J u) := by
  sorry

/-- **Proposition VII.1.1** (Ekeland and Témam 1999, Chapter VII, Section 1.1, pp. 189–190):
strong convergence of Uzawa's primal-dual algorithm to a saddle point. -/
theorem uzawa_tendsto {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {A : Set V} {B : Set Z} (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B)
    {J : V → ℝ} {J' : V → StrongDual ℝ V} {Φ : V → Z}
    (hJ_deriv : ∀ u ∈ A, ∀ w, HasDerivAt (fun t : ℝ => J (u + t • w)) (J' u w) 0)
    {α c : ℝ} (hα : 0 < α)
    (hJ_mono : ∀ u ∈ A, ∀ v ∈ A, α * ‖u - v‖ ^ 2 ≤ (J' u - J' v) (u - v))
    (hΦ_conv : ∀ p ∈ B, ConvexOn ℝ A (fun v => ⟪p, Φ v⟫))
    (hΦ_lip : ∀ u ∈ A, ∀ v ∈ A, ‖Φ u - Φ v‖ ≤ c * ‖u - v‖)
    {u_bar : V} (hu_bar : u_bar ∈ A) {p_bar : Z} (hp_bar : p_bar ∈ B)
    (hsaddle : IsSaddlePointOn A B (fun u p => J u + ⟪p, Φ u⟫) u_bar p_bar)
    {u : ℕ → V} {p : ℕ → Z} {ρ : ℕ → ℝ} {ρ_min ρ_max : ℝ}
    (hρ_min : 0 < ρ_min) (hρ_bounds : ∀ n, ρ_min ≤ ρ n ∧ ρ n ≤ ρ_max)
    (hρ_max : c ^ 2 * ρ_max < 2 * α)
    (hu_mem : ∀ n, u n ∈ A)
    (hu_min : ∀ n, ∀ v ∈ A, J (u n) + ⟪p n, Φ (u n)⟫ ≤ J v + ⟪p n, Φ v⟫)
    (hp_mem : ∀ n, p n ∈ B)
    (hp_proj : ∀ n, ∀ q ∈ B,
      ‖(p n + ρ n • Φ (u n)) - p (n + 1)‖ ≤ ‖(p n + ρ n • Φ (u n)) - q‖) :
    Tendsto u atTop (𝓝 u_bar) := by
  sorry

/-- **Proposition VII.1.2, contraction step** (Ekeland and Témam 1999, Chapter VII, Section 1.2,
pp. 191–192): for symmetric coercive `A` and `0 < ρ₁` with `ρ₁ * ‖A‖ < 2`, `I - ρ₁ • A` is a
strict contraction. -/
theorem norm_id_sub_smul_lt_one_of_symmetric_coercive {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →L[ℝ] V) {α : ℝ} (hα : 0 < α)
    (hA_symm : ∀ u v : V, ⟪A u, v⟫ = ⟪u, A v⟫)
    (hA_coer : ∀ v : V, α * ‖v‖ ^ 2 ≤ ⟪A v, v⟫)
    {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁_max : ρ₁ * ‖A‖ < 2) :
    ‖ContinuousLinearMap.id ℝ V - ρ₁ • A‖ < 1 := by
  sorry

/-- **Proposition VII.1.2** (Ekeland and Témam 1999, Chapter VII, Section 1.2, pp. 191–193):
strong convergence of the Arrow–Hurwicz algorithm for a quadratic Lagrangian. -/
theorem arrow_hurwicz_tendsto {V Z : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {B : Set Z} (hB_conv : Convex ℝ B)
    (A : V →L[ℝ] V) (ℓ : V) (Φ : V →L[ℝ] Z)
    (hA_symm : ∀ u v : V, ⟪A u, v⟫ = ⟪u, A v⟫)
    {u_bar : V} {p_bar : Z} (hp_bar : p_bar ∈ B)
    (hsaddle : IsSaddlePointOn Set.univ B
      (fun u p => (1 / 2 : ℝ) * ⟪A u, u⟫ - ⟪ℓ, u⟫ + ⟪p, Φ u⟫) u_bar p_bar)
    {u : ℕ → V} {p : ℕ → Z} {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hstep : ρ₁ * ρ₂ * ‖Φ‖ ^ 2 < 2 * (1 - ‖ContinuousLinearMap.id ℝ V - ρ₁ • A‖))
    (hu_step : ∀ n, u (n + 1) = u n - ρ₁ • (A (u n) - ℓ + Φ.adjoint (p n)))
    (hp_mem : ∀ n, p n ∈ B)
    (hp_proj : ∀ n, ∀ q ∈ B,
      ‖(p n + ρ₂ • Φ (u (n + 1))) - p (n + 1)‖ ≤ ‖(p n + ρ₂ • Φ (u (n + 1))) - q‖) :
    Tendsto u atTop (𝓝 u_bar) := by
  sorry

end AnalysisBase.Convex
