/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: strict-touching form of the viscosity definition

Targets from `PDEBase.HamiltonJacobi.ViscosityStrictTest`, for Definition 1.5 of Chapter 1 of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each statement is the proved
one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Strict-touching test for subsolutions** (Tran, Definition 1.5(a), `chapter1-HJ.tex`,
lines 316–331, with Remark 1.6).

On an open time set `I`, `u` is a viscosity subsolution in the sense of the library (non-strict
local maxima of `u - φ`, `φ ∈ C¹`) if and only if the subsolution inequality holds for every
`φ ∈ C¹` such that `u (t₀, x₀) = φ (t₀, x₀)` and `u - φ` has a strict local maximum at
`(t₀, x₀)`, written `∀ᶠ p in 𝓝[≠] (t₀, x₀), u p - φ p < u (t₀, x₀) - φ (t₀, x₀)`. The inequality
uses the gradient of the test function, as in `IsViscositySubsolution`. -/
theorem isViscositySubsolution_iff_strictLocalMax {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsViscositySubsolution I H u ↔
      ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
        ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
          u (t₀, x₀) = φ (t₀, x₀) →
          (∀ᶠ p in 𝓝[≠] (t₀, x₀), u p - φ p < u (t₀, x₀) - φ (t₀, x₀)) →
            fderiv ℝ φ (t₀, x₀) (1, 0) +
              H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) ≤ 0 := by
  sorry

/-- **Strict-touching test for supersolutions** (Tran, Definition 1.5(b), `chapter1-HJ.tex`,
lines 316–331): the mirror image of `isViscositySubsolution_iff_strictLocalMax`, with strict local
minima of `u - φ`. -/
theorem isViscositySupersolution_iff_strictLocalMin {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsViscositySupersolution I H u ↔
      ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
        ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
          u (t₀, x₀) = φ (t₀, x₀) →
          (∀ᶠ p in 𝓝[≠] (t₀, x₀), u (t₀, x₀) - φ (t₀, x₀) < u p - φ p) →
            0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) +
              H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) := by
  sorry

/-- **Strict-touching test for solutions** (Tran, Definition 1.5(c)): a viscosity solution on an
open time set is exactly a function satisfying both strict-touching tests. -/
theorem isViscositySolution_iff_strictLocal {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsViscositySolution I H u ↔
      (∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
        ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
          u (t₀, x₀) = φ (t₀, x₀) →
          (∀ᶠ p in 𝓝[≠] (t₀, x₀), u p - φ p < u (t₀, x₀) - φ (t₀, x₀)) →
            fderiv ℝ φ (t₀, x₀) (1, 0) +
              H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) ≤ 0) ∧
      (∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
        ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
          u (t₀, x₀) = φ (t₀, x₀) →
          (∀ᶠ p in 𝓝[≠] (t₀, x₀), u (t₀, x₀) - φ (t₀, x₀) < u p - φ p) →
            0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) +
              H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))) := by
  sorry

end PDEBase.HamiltonJacobi

end
