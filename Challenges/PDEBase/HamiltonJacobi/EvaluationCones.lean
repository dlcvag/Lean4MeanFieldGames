/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import PDEBase.Spec.HamiltonJacobi.EvaluationCones

/-!
# Challenge: the sets `F_λ`, `F_0` and the evaluation cones `G_{z,λ}`, `G_0`

Targets from `PDEBase.HamiltonJacobi.EvaluationCones`, for Lemmas 6.1, 6.2 and 6.5 and
Proposition 6.7 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-convextorus.tex`, lines 105–192 and 314–424). Each statement is the proved one, with
`sorry` for its proof. The statement of
`linearMap_grad_inner_eq_zero_of_nonneg_on_evalConeZero` names the target
`isPeriodicContinuousOnBall_grad_inner` as the proof that its function lies in the submodule.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Lemma 6.1** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`lem: F lam convex`, `chapter-convextorus.tex`, lines 116–118; proof lines 161–180):
for `h > 0` and `λ > 0`, the set `F_λ = evalSet h lam` is convex. -/
theorem convex_evalSet {n : ℕ} {h lam : ℝ} (hh : 0 < h) (_hlam : 0 < lam) :
    Convex ℝ (evalSet (n := n) h lam) := by
  sorry

/-- **Lemma 6.2** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`lem: G z lam cone`, `chapter-convextorus.tex`, lines 126–128; proof lines 183–192):
for `h > 0`, `λ > 0`, and `z ∈ ℝⁿ`, the evaluation cone `G_{z,λ} = evalCone h z lam` is a convex
cone with vertex at the origin. -/
theorem evalCone_isConvexCone {n : ℕ} {h lam : ℝ} (hh : 0 < h) (_hlam : 0 < lam)
    (z : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (evalCone h z lam) ∧
      (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) ∈ evalCone h z lam ∧
      ∀ s : ℝ, 0 ≤ s → ∀ f ∈ evalCone h z lam, s • f ∈ evalCone h z lam := by
  sorry

/-- **Lemma 6.5** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label `lem: F0 G0`,
`chapter-convextorus.tex`, lines 318–328):
for `h > 0`, `F_0 = evalSetZero h` is convex, and `G_0 = evalConeZero h` is a convex cone with
vertex at the origin. -/
theorem evalSetZero_convex_and_evalConeZero_isConvexCone {n : ℕ} {h : ℝ} (hh : 0 < h) :
    Convex ℝ (evalSetZero (n := n) h) ∧
      Convex ℝ (evalConeZero (n := n) h) ∧
      (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) ∈ evalConeZero (n := n) h ∧
      ∀ s : ℝ, 0 ≤ s → ∀ f ∈ evalConeZero (n := n) h, s • f ∈ evalConeZero (n := n) h := by
  sorry

/-- For `ψ ∈ C²(ℝⁿ)` that is `ℤⁿ`-periodic, `(y, v) ↦ ⟪v, ∇ψ(y)⟫` belongs to
`PeriodicContinuousBall n h`. -/
theorem isPeriodicContinuousOnBall_grad_inner {n : ℕ} (h : ℝ)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψ_per : AnalysisBase.Domains.IsPeriodic ψ) :
    IsPeriodicContinuousOnBall h
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        inner ℝ q.2 (gradient ψ q.1)) := by
  sorry

/-- **Proposition 6.7, membership part** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `prop: further on dual of G0`, `chapter-convextorus.tex`, lines 408–424):
for `h > 0` and every `ψ ∈ C²(ℝⁿ)` that is `ℤⁿ`-periodic, both `(y, v) ↦ ⟪v, ∇ψ(y)⟫` and its
negative belong to `G_0 = evalConeZero h`. -/
theorem grad_inner_mem_evalConeZero {n : ℕ} {h : ℝ} (hh : 0 < h)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψ_per : AnalysisBase.Domains.IsPeriodic ψ) :
    (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      inner ℝ q.2 (gradient ψ q.1)) ∈ evalConeZero h ∧
    -(fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      inner ℝ q.2 (gradient ψ q.1)) ∈ evalConeZero h := by
  sorry

/-- **Proposition 6.7, linear-functional part** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `prop: further on dual of G0`, `chapter-convextorus.tex`, lines 408–424):
every `ℝ`-linear functional `Λ` on `PeriodicContinuousBall n h` that is nonnegative on `G_0`
vanishes on `(y, v) ↦ ⟪v, ∇ψ(y)⟫` for every `ℤⁿ`-periodic `ψ ∈ C²(ℝⁿ)`. -/
theorem linearMap_grad_inner_eq_zero_of_nonneg_on_evalConeZero {n : ℕ} {h : ℝ} (hh : 0 < h)
    (Λ : PeriodicContinuousBall n h →ₗ[ℝ] ℝ)
    (hΛ : ∀ f : PeriodicContinuousBall n h, f.1 ∈ evalConeZero h → 0 ≤ Λ f)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψ_per : AnalysisBase.Domains.IsPeriodic ψ) :
    Λ ⟨fun q => inner ℝ q.2 (gradient ψ q.1),
      isPeriodicContinuousOnBall_grad_inner h hψ hψ_per⟩ = 0 := by
  sorry

end PDEBase.HamiltonJacobi
