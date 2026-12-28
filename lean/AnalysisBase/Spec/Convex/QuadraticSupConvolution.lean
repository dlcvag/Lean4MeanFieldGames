/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: quadratic sup- and inf-convolutions

Definitions only, part of the trusted specification layer: Definition F.1
(`appendix-sup-convolution.tex`, lines 22–35) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory
and Applications*. They were moved here unchanged from `AnalysisBase.Convex.QuadraticSupConvolution`
(`docs/SPEC_CHANGES.md`, 11 December 2026).

## Main definitions

* `AnalysisBase.Convex.quadraticSupConvolution`: `u^ε(x) = sup_y (u y - ‖y - x‖² / (2 ε))`.
* `AnalysisBase.Convex.quadraticInfConvolution`: `u_ε(x) = inf_y (u y + ‖y - x‖² / (2 ε))`.
-/

open Set
open scoped RealInnerProductSpace

namespace AnalysisBase.Convex

/-- **Definition F.1** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-sup-convolution.tex`, lines 22–35):
The quadratic sup-convolution of `u : EuclideanSpace ℝ (Fin n) → ℝ` with parameter `ε : ℝ`. -/
noncomputable def quadraticSupConvolution {n : ℕ} (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨆ y : EuclideanSpace ℝ (Fin n), (u y - ‖y - x‖ ^ 2 / (2 * ε))

/-- **Definition F.1** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-sup-convolution.tex`, lines 22–35):
The quadratic inf-convolution of `u : EuclideanSpace ℝ (Fin n) → ℝ` with parameter `ε : ℝ`. -/
noncomputable def quadraticInfConvolution {n : ℕ} (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨅ y : EuclideanSpace ℝ (Fin n), (u y + ‖y - x‖ ^ 2 / (2 * ε))

end AnalysisBase.Convex
