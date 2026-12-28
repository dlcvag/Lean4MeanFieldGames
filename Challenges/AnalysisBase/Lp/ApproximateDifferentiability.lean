/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Lp.Approximate

/-!
# Challenge: approximate differentiability

Targets for `AnalysisBase.Lp.ApproximateDifferentiability`: an approximate derivative is the
approximate limit of its difference quotient, it is unique, and the approximate derivative of a
function on its zero set is zero (Evans–Gariepy, Definition 6.1 and Theorem 6.3, printed
pp. 262–263).
-/

namespace AnalysisBase.Lp

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology Pointwise

/-- Equivalence between `HasApproxFDerivAt` and `HasApproxLimit` (Evans–Gariepy, Definition 6.1,
p. 262, and Definition 1.27, p. 56) applied to the difference quotient punctured at `y = x` (where
`‖y - x‖⁻¹` is evaluated only for `y ≠ x`, avoiding division by zero). For `y ≠ x`,
`‖‖y - x‖⁻¹ • (f y - f x - L (y - x)) - 0‖ = ‖f y - f x - L (y - x)‖ / ‖y - x‖`. -/
theorem hasApproxFDerivAt_iff_hasApproxLimit {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    HasApproxFDerivAt f L x ↔
      HasApproxLimit
        (fun y => if y = x then 0 else ‖y - x‖⁻¹ • (f y - f x - L (y - x))) x 0 := by
  sorry

/-- **Uniqueness of approximate derivatives** (Evans–Gariepy, Theorem 6.3, first assertion,
p. 262): if `L` and `L'` are both approximate derivatives of `f : ℝ^n → ℝ^m` at `x ∈ ℝ^n`, then
`L = L'`. -/
theorem HasApproxFDerivAt.unique {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {L L' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (h : HasApproxFDerivAt f L x) (h' : HasApproxFDerivAt f L' x) : L = L' := by
  sorry

/-- **Approximate derivative on `{f = 0}` for `ℒⁿ`-measurable zero sets** (Evans–Gariepy,
Theorem 6.3, second assertion, p. 262): if `{x ∈ ℝ^n | f x = 0}` is `ℒⁿ`-measurable
(`NullMeasurableSet {x | f x = 0} volume`), then `f` is approximately differentiable with
approximate derivative `0` at `ℒⁿ`-almost every `x ∈ {f = 0}`. -/
theorem ae_hasApproxFDerivAt_zero_of_nullMeasurableSet {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hZ : NullMeasurableSet {x | f x = 0} volume) :
    ∀ᵐ x ∂volume.restrict {x | f x = 0},
      HasApproxFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) x := by
  sorry

/-- **Approximate derivative on `{f = 0}` for `ℒⁿ`-measurable maps** (Evans–Gariepy, Theorem 6.3,
second assertion, p. 262): if `f : ℝ^n → ℝ^m` is `ℒⁿ`-measurable (`AEMeasurable f volume`), then
`f` is approximately differentiable with approximate derivative `0` at `ℒⁿ`-almost every
`x ∈ {f = 0}`. -/
theorem ae_hasApproxFDerivAt_zero {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : AEMeasurable f volume) :
    ∀ᵐ x ∂volume.restrict {x | f x = 0},
      HasApproxFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) x := by
  sorry

/-- Unrestricted almost-everywhere form of `ae_hasApproxFDerivAt_zero`. -/
theorem ae_hasApproxFDerivAt_zero_of_eq_zero {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : AEMeasurable f volume) :
    ∀ᵐ x ∂volume, f x = 0 →
      HasApproxFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) x := by
  sorry

/-- **Unconditional locality of the approximate derivative on `{f = 0}`** (Evans–Gariepy,
Theorem 6.3, second assertion, p. 262): for arbitrary `f : ℝ^n → ℝ^m` (with no measurability
hypothesis on `f` or `{f = 0}`), at `ℒⁿ`-almost every `x ∈ ℝ^n` with `f x = 0`, any approximate
derivative `L` of `f` at `x` satisfies `L = 0`. -/
theorem ae_eq_zero_of_hasApproxFDerivAt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    ∀ᵐ x ∂volume, f x = 0 →
      ∀ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m),
        HasApproxFDerivAt f L x → L = 0 := by
  sorry

end AnalysisBase.Lp
