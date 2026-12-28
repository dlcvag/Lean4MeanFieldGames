/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: extrema at the terminal time

Targets from `PDEBase.HamiltonJacobi.ViscosityTerminal`, for Lemma 1.22 of Chapter 1 of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each statement is the proved
one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Extrema at a terminal time: subsolution case** (Evans, *Partial Differential Equations*,
2nd ed., §10.2, Lemma, printed pp. 586–587).

If `u` is continuous on `(0, T] × ℝ^d` and is a viscosity subsolution of
`∂_t u + H₀(D_x u, x) = 0` on `(0, T) × ℝ^d` with `H₀` continuous, then the subsolution
inequality holds at every point `(t₀, x₀) ∈ (0, T] × ℝ^d` (including `t₀ = T`) where `u - φ`
attains a local maximum relative to `(0, T] × ℝ^d` for `φ ∈ C^1(ℝ × ℝ^d)`. -/
theorem viscositySubsolution_terminal_max
    {d : ℕ} {T : ℝ} (hT : 0 < T)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀ : Continuous (Function.uncurry H₀))
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContinuousOn u (Set.Ioc 0 T ×ˢ Set.univ))
    (hsub : IsViscositySubsolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioc 0 T) (x₀ : EuclideanSpace ℝ (Fin d))
    (hmax : IsLocalMaxOn (fun p => u p - φ p) (Set.Ioc 0 T ×ˢ Set.univ) (t₀, x₀)) :
    fderiv ℝ φ (t₀, x₀) (1, 0) +
      H₀ ((fderiv ℝ φ (t₀, x₀)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x₀ ≤ 0 := by
  sorry

/-- **Extrema at a terminal time: supersolution case** (Evans, *Partial Differential Equations*,
2nd ed., §10.2, Lemma, printed pp. 586–587).

If `u` is continuous on `(0, T] × ℝ^d` and is a viscosity supersolution of
`∂_t u + H₀(D_x u, x) = 0` on `(0, T) × ℝ^d` with `H₀` continuous, then the supersolution
inequality holds at every point `(t₀, x₀) ∈ (0, T] × ℝ^d` (including `t₀ = T`) where `u - φ`
attains a local minimum relative to `(0, T] × ℝ^d` for `φ ∈ C^1(ℝ × ℝ^d)`. -/
theorem viscositySupersolution_terminal_min
    {d : ℕ} {T : ℝ} (hT : 0 < T)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀ : Continuous (Function.uncurry H₀))
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContinuousOn u (Set.Ioc 0 T ×ˢ Set.univ))
    (hsup : IsViscositySupersolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioc 0 T) (x₀ : EuclideanSpace ℝ (Fin d))
    (hmin : IsLocalMinOn (fun p => u p - φ p) (Set.Ioc 0 T ×ˢ Set.univ) (t₀, x₀)) :
    0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) +
      H₀ ((fderiv ℝ φ (t₀, x₀)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x₀ := by
  sorry

/-- **Extrema at a terminal time** (Evans, *Partial Differential Equations*, 2nd ed., §10.2, Lemma,
printed pp. 586–587).

If `u` is continuous on `(0, T] × ℝ^d` and is a viscosity solution of `∂_t u + H₀(D_x u, x) = 0`
on `(0, T) × ℝ^d` with `H₀` continuous, then both the viscosity subsolution inequality (at local
maxima relative to `(0, T] × ℝ^d`) and the viscosity supersolution inequality (at local minima
relative to `(0, T] × ℝ^d`) hold up to and including the terminal time `t₀ = T`. -/
theorem viscositySolution_terminal_extrema
    {d : ℕ} {T : ℝ} (hT : 0 < T)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀ : Continuous (Function.uncurry H₀))
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContinuousOn u (Set.Ioc 0 T ×ˢ Set.univ))
    (hsol : IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u) :
    (∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
      ∀ t₀ ∈ Set.Ioc 0 T, ∀ x₀ : EuclideanSpace ℝ (Fin d),
        IsLocalMaxOn (fun p => u p - φ p) (Set.Ioc 0 T ×ˢ Set.univ) (t₀, x₀) →
          fderiv ℝ φ (t₀, x₀) (1, 0) +
            H₀ ((fderiv ℝ φ (t₀, x₀)).comp
              (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x₀ ≤ 0) ∧
    (∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 φ →
      ∀ t₀ ∈ Set.Ioc 0 T, ∀ x₀ : EuclideanSpace ℝ (Fin d),
        IsLocalMinOn (fun p => u p - φ p) (Set.Ioc 0 T ×ˢ Set.univ) (t₀, x₀) →
          0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) +
            H₀ ((fderiv ℝ φ (t₀, x₀)).comp
              (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x₀) := by
  sorry

end PDEBase.HamiltonJacobi

end
