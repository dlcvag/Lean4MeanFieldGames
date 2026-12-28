/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Specification: the generator of an Itô diffusion

Definitions only. This file is part of the trusted specification layer.

Øksendal, *Stochastic Differential Equations*, Definition 7.3.1: the (infinitesimal) generator `A`
of an Itô diffusion `X` is `A f(x) = lim_{t ↓ 0} (E^x[f(X_t)] - f(x)) / t`. The set of functions
`f : ℝⁿ → ℝ` for which the limit exists at `x` is `D_A(x)`, and `D_A` is the set of functions for
which it exists at every `x`.

`HasGeneratorAt X P f x a` says that the limit exists and is `a`, for the process `X` started at
`x`, as Mathlib's `HasDerivAt` does for derivatives. So `f ∈ D_A(x)` is
`∃ a, HasGeneratorAt X P f x a`, and `A f(x)` is this `a`, which is unique. The expectations must
exist for small `t > 0`: Lean's integral of a function that isn't integrable is `0`, and without
this condition the limit could exist for the wrong reason.

`diffusionOperator b σ f x` is the second order differential operator on the right side of (7.3.3),
`L f(x) = ∑_i b_i(x) ∂_i f(x) + ½ ∑_{i,j} (σ σᵀ)_{ij}(x) ∂_ij f(x)`, which the book calls `L_X`.
Its derivatives are Fréchet derivatives in the directions of the standard basis vectors, as in the
general Itô formula. They are the partial derivatives when `f` is `C²`.

## Main definitions

* `AnalysisBase.Stochastic.HasGeneratorAt`: the generator at a point (Øksendal, Definition 7.3.1).
* `AnalysisBase.Stochastic.diffusionOperator`: the differential operator of a diffusion (Øksendal,
  (7.3.3) and p. 127).
-/

open MeasureTheory Filter
open scoped NNReal Topology

namespace AnalysisBase.Stochastic

/-- **The generator at a point** (Øksendal, Definition 7.3.1): `HasGeneratorAt X P f x a` says that
`(E[f(X_t)] - f(x)) / t → a` as `t ↓ 0`, where the expectations exist for small `t > 0`. For an Itô
diffusion `X` started at `x` this is `f ∈ D_A(x)` and `A f(x) = a`. -/
structure HasGeneratorAt {Ω E : Type*} {mΩ : MeasurableSpace Ω} (X : ℝ≥0 → Ω → E)
    (P : Measure Ω) (f : E → ℝ) (x : E) (a : ℝ) : Prop where
  /-- `E[f(X_t)]` exists for small `t > 0`. -/
  eventually_integrable : ∀ᶠ t in 𝓝[>] (0 : ℝ≥0), Integrable (fun ω ↦ f (X t ω)) P
  /-- `(E[f(X_t)] - f(x)) / t → a` as `t ↓ 0`. -/
  tendsto : Tendsto (fun t : ℝ≥0 ↦ (∫ ω, f (X t ω) ∂P - f x) / t) (𝓝[>] 0) (𝓝 a)

/-- **The differential operator of a diffusion** (Øksendal, (7.3.3) and p. 127):
`L f(x) = ∑_i b_i(x) ∂_i f(x) + ½ ∑_{i,j} (σ σᵀ)_{ij}(x) ∂_ij f(x)`, for the drift coefficient
`b : ℝⁿ → ℝⁿ` and the diffusion coefficient `σ : ℝⁿ → ℝ^{n×m}`. -/
noncomputable def diffusionOperator {n m : ℕ}
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, b x i * fderiv ℝ f x (EuclideanSpace.single i 1) +
    (∑ i, ∑ j, (∑ l, σ x i l * σ x j l) *
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1)) / 2

end AnalysisBase.Stochastic
