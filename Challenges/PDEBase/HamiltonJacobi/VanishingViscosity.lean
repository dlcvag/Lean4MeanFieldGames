/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: the vanishing viscosity limit

Targets from `PDEBase.HamiltonJacobi.VanishingViscosity`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Vanishing viscosity limit is a viscosity solution** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, Theorem 1.13, label
`Existence of viscosity solution via vanishing viscosity method.`, `chapter1-HJ.tex`,
lines 659–675; proof lines 682–699):

If `H` is continuous, `ε_k > 0` with `ε_k → 0`, and `u_k` are solutions of
`∂_t u_k + H(D_x u_k) = ε_k Δ_x u_k` on `(0, ∞) × ℝ^d` (continuous on `(0, ∞) × ℝ^d`,
differentiable in `t`, and `C²` in `x`) converging locally uniformly on `(0, ∞) × ℝ^d` to `u`,
then `u` is a viscosity solution of `∂_t u + H(D_x u) = 0` on `(0, ∞) × ℝ^d`. -/
theorem viscositySolution_of_vanishing_viscosity {d : ℕ}
    {H : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ} (hH_cont : Continuous H)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_tend : Tendsto ε atTop (𝓝 0))
    {uk : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (huk_cont : ∀ k, ContinuousOn (uk k) (Set.Ioi 0 ×ˢ Set.univ))
    (huk_diff_t : ∀ k, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      DifferentiableAt ℝ (fun s => uk k (s, x)) t)
    (huk_c2_x : ∀ k, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      ContDiffAt ℝ 2 (fun y => uk k (t, y)) x)
    (huk_pde : ∀ k, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      deriv (fun s => uk k (s, x)) t + H (fderiv ℝ (fun y => uk k (t, y)) x) =
        ε k * Laplacian.laplacian (fun y => uk k (t, y)) x)
    (hu_tend : TendstoLocallyUniformlyOn uk u atTop (Set.Ioi 0 ×ˢ Set.univ)) :
    IsViscositySolution (Set.Ioi 0) (fun _ _ p => H p) u := by
  sorry

/-- **Existence of a viscosity solution via the vanishing viscosity method** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.13, label
`Existence of viscosity solution via vanishing viscosity method.`, `chapter1-HJ.tex`,
lines 659–675; proof lines 677–700):

Suppose `H` is continuous, `ε_k > 0` with `ε_k → 0`, and `u_k` are solutions of
`∂_t u_k + H(D_x u_k) = ε_k Δ_x u_k` on `(0, ∞) × ℝ^d` (continuous on `[0, ∞) × ℝ^d`,
differentiable in `t` and `C²` in `x` on `(0, ∞) × ℝ^d`), with initial datum `u_k(0, x) = u₀(x)`
and uniform derivative bound `|∂_t u_k| + ‖D_x u_k‖ ≤ C` on `(0, ∞) × ℝ^d`.
Then there exist a strictly increasing subsequence `σ : ℕ → ℕ` and a continuous function
`u` on `[0, ∞) × ℝ^d` such that `u_{σ j} → u` locally uniformly on `[0, ∞) × ℝ^d`,
`u(0, x) = u₀(x)` for all `x`, and `u` is a viscosity solution of `∂_t u + H(D_x u) = 0` on
`(0, ∞) × ℝ^d`. -/
theorem exists_vanishing_viscosity_limit {d : ℕ}
    {H : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ} (hH_cont : Continuous H)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_tend : Tendsto ε atTop (𝓝 0))
    {uk : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (huk_cont : ∀ k, ContinuousOn (uk k) (Set.Ici 0 ×ˢ Set.univ))
    (huk_diff_t : ∀ k, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      DifferentiableAt ℝ (fun s => uk k (s, x)) t)
    (huk_c2_x : ∀ k, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      ContDiffAt ℝ 2 (fun y => uk k (t, y)) x)
    (huk_pde : ∀ k, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      deriv (fun s => uk k (s, x)) t + H (fderiv ℝ (fun y => uk k (t, y)) x) =
        ε k * Laplacian.laplacian (fun y => uk k (t, y)) x)
    (huk_init : ∀ k, ∀ x : EuclideanSpace ℝ (Fin d), uk k (0, x) = u₀ x)
    (huk_bound : ∀ k, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      |deriv (fun s => uk k (s, x)) t| + ‖fderiv ℝ (fun y => uk k (t, y)) x‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      StrictMono σ ∧
      ContinuousOn u (Set.Ici 0 ×ˢ Set.univ) ∧
      TendstoLocallyUniformlyOn (fun j => uk (σ j)) u atTop (Set.Ici 0 ×ˢ Set.univ) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), u (0, x) = u₀ x) ∧
      IsViscositySolution (Set.Ioi 0) (fun _ _ p => H p) u := by
  sorry

end PDEBase.HamiltonJacobi

end
