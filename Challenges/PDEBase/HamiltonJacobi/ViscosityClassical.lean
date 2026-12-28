/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: Classical solutions are viscosity solutions

Targets for `PDEBase.HamiltonJacobi.ViscosityBasics` (Evans, §10.1.2, printed pp. 583–584): on an
open time set, a function that is differentiable and satisfies the Hamilton–Jacobi inequality (or
equation) pointwise is a viscosity subsolution (supersolution, solution).
-/

open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Convolution NNReal

namespace PDEBase.HamiltonJacobi

/-- **Classical subsolutions are viscosity subsolutions** (Evans, *Partial Differential Equations*,
2nd ed., §10.1.2, printed pp. 583–584).

Let `I` be open. If `u` is differentiable at every point `(t, x) ∈ I × ℝ^d` and satisfies
`∂_t u(t, x) + H(t, x, D_x u(t, x)) ≤ 0` pointwise on `I × ℝ^d`, then `u` is a viscosity
subsolution on `I × ℝ^d`. Openness is needed because the definition tests with maxima relative to
`I × ℝ^d`: at a point on the boundary of `I` in time such a maximum doesn't force
`D(u - φ) = 0`. Because `DifferentiableAt ℝ u (t, x)` is assumed at every `(t, x)` in
`I × ℝ^d`, both `deriv (fun s => u (s, x)) t` and `fderiv ℝ (fun y => u (t, y)) x` are genuine
derivatives rather than junk values. -/
theorem isViscositySubsolution_of_classical
    {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hdu : ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin d), DifferentiableAt ℝ u (t, x))
    (hpde : ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin d),
      deriv (fun s => u (s, x)) t + H t x (fderiv ℝ (fun y => u (t, y)) x) ≤ 0) :
    IsViscositySubsolution I H u := by
  sorry

/-- **Classical supersolutions are viscosity supersolutions** (Evans, *Partial Differential
Equations*, 2nd ed., §10.1.2, printed pp. 583–584).

Let `I` be open. If `u` is differentiable at every point `(t, x) ∈ I × ℝ^d` and satisfies
`0 ≤ ∂_t u(t, x) + H(t, x, D_x u(t, x))` pointwise on `I × ℝ^d`, then `u` is a viscosity
supersolution on `I × ℝ^d`. -/
theorem isViscositySupersolution_of_classical
    {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hdu : ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin d), DifferentiableAt ℝ u (t, x))
    (hpde : ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin d),
      0 ≤ deriv (fun s => u (s, x)) t + H t x (fderiv ℝ (fun y => u (t, y)) x)) :
    IsViscositySupersolution I H u := by
  sorry

/-- **Classical solutions are viscosity solutions** (Evans, *Partial Differential Equations*,
2nd ed., §10.1.2, printed pp. 583–584).

Let `I` be open. If `u` is differentiable at every point `(t, x) ∈ I × ℝ^d` and satisfies
`∂_t u(t, x) + H(t, x, D_x u(t, x)) = 0` pointwise on `I × ℝ^d`, then `u` is a viscosity solution
on `I × ℝ^d`. Evans states this for `u ∈ C^1(ℝ^n × [0, ∞))` on `I = (0, ∞)`; pointwise
differentiability on `I × ℝ^d` is weaker and requires neither boundedness, uniform continuity, nor
continuity of `H`. -/
theorem isViscositySolution_of_classical
    {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hdu : ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin d), DifferentiableAt ℝ u (t, x))
    (hpde : ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin d),
      deriv (fun s => u (s, x)) t + H t x (fderiv ℝ (fun y => u (t, y)) x) = 0) :
    IsViscositySolution I H u := by
  sorry

end PDEBase.HamiltonJacobi
