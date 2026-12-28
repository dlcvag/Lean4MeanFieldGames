/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.FrechetDifferentials
import AnalysisBase.Spec.Convex.QuadraticSupConvolution

/-!
# Challenge: properties of the quadratic sup-convolution

Targets from `AnalysisBase.Convex.QuadraticSupConvolutionDifferentials` and the module it imports,
for Appendix F of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`appendix-sup-convolution.tex`): the relation between the inf- and sup-convolutions stated after
Definition F.1, and Proposition F.2 (i), (ii) and (iii). Each statement is the proved one, with
`sorry` for its proof.
-/

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace AnalysisBase.Convex

/-- **Remark after Definition F.1** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-sup-convolution.tex`, lines 39–43):
The quadratic inf-convolution of `u` is minus the quadratic sup-convolution of `-u`. -/
theorem quadraticInfConvolution_eq_neg_quadraticSupConvolution {n : ℕ} (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadraticInfConvolution ε u x = -quadraticSupConvolution ε (-u) x := by
  sorry

/-- **Proposition F.2(i)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-sup-convolution.tex`, lines 46–54; proof at lines 67–74):
If `ε > 0` and `|u y| ≤ M` for all `y`, then `-M ≤ u x ≤ u^ε(x) ≤ M` for every `x`. -/
theorem quadraticSupConvolution_bounds {n : ℕ} {ε M : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hbound : ∀ y, |u y| ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    -M ≤ u x ∧ u x ≤ quadraticSupConvolution ε u x ∧ quadraticSupConvolution ε u x ≤ M := by
  sorry

/-- **Proposition F.2(ii)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-sup-convolution.tex`, line 55; proof at lines 75–79):
If `ε > 0` and `|u y| ≤ M` for all `y`, then `x ↦ u^ε(x) + ‖x‖² / (2 * ε)` is convex on `ℝⁿ`. -/
theorem convexOn_quadraticSupConvolution_add_sq {n : ℕ} {ε M : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hbound : ∀ y, |u y| ≤ M) :
    ConvexOn ℝ Set.univ (fun x => quadraticSupConvolution ε u x + ‖x‖ ^ 2 / (2 * ε)) := by
  sorry

/-- **Proposition F.2(iii)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-sup-convolution.tex`, lines 56–59; proof at lines 83–109):
If `ε > 0`, `u` is upper semicontinuous, `|u y| ≤ M` for all `y`, and `p ∈ D⁺ u^ε(x)`, then
`‖p‖ ≤ 2 * √(M / ε)` and `p ∈ D⁺ u(x + ε • p)`. -/
theorem quadraticSupConvolution_isSupergradient_norm_le_and_shift {n : ℕ} {ε M : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (husc : UpperSemicontinuous u)
    (hbound : ∀ y, |u y| ≤ M) {x p : EuclideanSpace ℝ (Fin n)}
    (hp : IsSupergradient (quadraticSupConvolution ε u) x p) :
    ‖p‖ ≤ 2 * Real.sqrt (M / ε) ∧ IsSupergradient u (x + ε • p) p := by
  sorry

end AnalysisBase.Convex
