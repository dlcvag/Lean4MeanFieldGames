/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Specification: vector calculus on the periodic cell

Definitions only. This file is part of the trusted specification layer.

## Main definitions

* `AnalysisBase.Domains.dtVec`: the time derivative `∂ₜ f (t, x)` of a time-dependent function.
* `AnalysisBase.Domains.divVec`: the divergence `∑ᵢ ∂ᵢ Fᵢ` of a vector field.
* `AnalysisBase.Domains.jac`: the spatial Jacobian matrix `(∂ⱼ vᵢ)ᵢⱼ` of a time-dependent field.
* `AnalysisBase.Domains.matDeriv`: the material derivative `D_t f = ∂ₜ f + ∑ᵢ vᵢ ∂ᵢ f`.
* `AnalysisBase.Domains.matDerivVec`: the vector material derivative `(D_t w)ᵢ = D_t wᵢ`.

All of them use the classical `fderiv`-based `partialDeriv` of `AnalysisBase.Spec.Domains.Torus`:
the values are `0` where a function is not differentiable, so statements that use them carry
smoothness hypotheses.
-/

open scoped BigOperators Matrix

namespace AnalysisBase.Domains

noncomputable section

variable {d : ℕ}

/-- The time derivative `∂ₜ f (t, x)` of a time-dependent function on the Euclidean space. -/
def dtVec (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun τ => f τ x) t

/-- The divergence `∑ᵢ ∂ᵢ Fᵢ` of a vector field on the Euclidean space. -/
def divVec (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    : ℝ :=
  ∑ i : Fin d, partialDeriv i (fun y => F y i) x

/-- The spatial Jacobian matrix `(∂ⱼ vᵢ (t, x))ᵢⱼ` of a time-dependent vector field. -/
def jac (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => partialDeriv j (fun y => v t y i) x

/-- The material derivative `D_t f = ∂ₜ f + ∑ᵢ vᵢ ∂ᵢ f`. -/
def matDeriv (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dtVec f t x + ∑ i : Fin d, v t x i * partialDeriv i (f t) x

/-- The vector material derivative `(D_t w)ᵢ = D_t (wᵢ)`. -/
def matDerivVec (v w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => matDeriv (fun τ y => w τ y i) v t x

end

end AnalysisBase.Domains
