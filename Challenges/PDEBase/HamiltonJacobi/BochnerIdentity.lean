/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Bochner's identity and Bernstein's identity for the gradient norm squared

Pointwise differential identities on `EuclideanSpace ℝ (Fin d)` for `y ↦ ‖gradient u y‖ ^ 2`:
its first Fréchet derivative, Bochner's identity for its Laplacian, and Bernstein's identity
for solutions of the stationary quadratic Hamilton–Jacobi equation.
-/

open Filter Topology Laplacian
open scoped RealInnerProductSpace BigOperators

namespace PDEBase.HamiltonJacobi

/-- **First derivative of `‖gradient u ·‖ ^ 2`** (Gomes–Pimentel–Voskanyan 2016, Lemma 3.10 proof,
Section 3.3, printed pp. 25–26). If `u` is `C^2` at `x`, then `y ↦ ‖gradient u y‖ ^ 2` is Fréchet
differentiable at `x` with derivative `2 • D²u(x)(gradient u x, ·)`. -/
theorem hasFDerivAt_norm_gradient_sq {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    HasFDerivAt (fun y => ‖gradient u y‖ ^ 2)
      ((2 : ℝ) • fderiv ℝ (fderiv ℝ u) x (gradient u x)) x := by
  sorry

/-- **Bochner's pointwise identity on `EuclideanSpace ℝ (Fin d)`** (Gomes–Pimentel–Voskanyan 2016,
Lemma 3.10 / Section 3.3, eq. (3.19), printed pp. 25–26). For any function `u` that is `C^3` at
`x`, the Laplacian of `‖gradient u ·‖ ^ 2` at `x` equals twice the squared Frobenius norm of the
Hessian of `u` at `x` plus `2 * ⟪gradient u x, gradient (Δ u) x⟫`. -/
theorem laplacian_norm_gradient_sq {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 3 u x) :
    Δ (fun y => ‖gradient u y‖ ^ 2) x =
      2 * (∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) ^ 2) +
      2 * ⟪gradient u x, gradient (Δ u) x⟫ := by
  sorry

/-- **Bernstein's pointwise identity for the stationary quadratic Hamilton–Jacobi equation**
(Gomes–Pimentel–Voskanyan 2016, Lemma 3.10 / Section 3.3, eq. (3.19), printed pp. 25–26). If `u`
is `C^3` at `x`, `V` has gradient `dV` at `x`, and `-Δ u + ‖gradient u ·‖ ^ 2 / 2 + V = Hbar`
holds in a neighborhood of `x`, then `v(y) := ‖gradient u y‖ ^ 2` satisfies
`-Δ v(x) + 2 |D²u(x)|² + ⟪gradient u x, gradient v x⟫ + 2 ⟪gradient u x, dV⟫ = 0`. -/
theorem bernstein_identity_stationary_hj {d : ℕ} {u V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x dV : EuclideanSpace ℝ (Fin d)} {Hbar : ℝ}
    (hu : ContDiffAt ℝ 3 u x) (hV : HasGradientAt V dV x)
    (hhj : ∀ᶠ y in 𝓝 x, -Δ u y + ‖gradient u y‖ ^ 2 / 2 + V y = Hbar) :
    -Δ (fun y => ‖gradient u y‖ ^ 2) x +
      2 * (∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) ^ 2) +
      ⟪gradient u x, gradient (fun y => ‖gradient u y‖ ^ 2) x⟫ +
      2 * ⟪gradient u x, dV⟫ = 0 := by
  sorry

end PDEBase.HamiltonJacobi
