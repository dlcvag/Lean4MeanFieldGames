/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Laplacian product and orthonormal-sum rules interface to TauCeti

Thin interface layer re-exporting `ContDiffAt.laplacian_fun_mul` and
`TauCeti.laplacian_eq_sum_fderiv_fderiv_apply` from TauCeti into `PDEBase.Elliptic` with
Mathlib-only signatures.
-/

noncomputable section

open scoped ContDiff Gradient InnerProductSpace Laplacian

namespace PDEBase.Elliptic

/-- **Leibniz rule for the Laplacian:** for scalar functions `f, g : E → ℝ` twice
differentiable (`ContDiffAt ℝ 2`) at `x`,
`Δ (f * g) x = f x * Δ g x + 2 * ⟪∇ f x, ∇ g x⟫ + g x * Δ f x`.
Upstream: `ContDiffAt.laplacian_fun_mul`. -/
theorem laplacian_fun_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y => f y * g y) x = f x * Δ g x + 2 * ⟪∇ f x, ∇ g x⟫_ℝ + g x * Δ f x :=
  hf.laplacian_fun_mul hg

/-- **Laplacian as sum of second directional derivatives along an orthonormal basis:** if
`fderiv ℝ f` is differentiable at `x`, then `Δ f x = ∑ i, ∂_{v i} (∂_{v i} f) x`.
Upstream: `TauCeti.laplacian_eq_sum_fderiv_fderiv_apply`. -/
theorem laplacian_eq_sum_fderiv_fderiv_apply {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E) {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    Δ f x = ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i) :=
  TauCeti.laplacian_eq_sum_fderiv_fderiv_apply v hf

end PDEBase.Elliptic
