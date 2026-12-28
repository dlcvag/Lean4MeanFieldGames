/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: Viscosity solutions — touching by `C^1` functions and smooth-test consistency

Targets from `PDEBase.HamiltonJacobi.ViscosityBasics`: touching by `C^1` functions and the
consistency of viscosity sub-, super- and full solutions at points of differentiability, stated
with the definitions `IsViscositySubsolution`, `IsViscositySupersolution` and
`IsViscositySolution` of `PDEBase.Spec.HamiltonJacobi.Viscosity`.
-/

open Set Filter Topology
open scoped ContDiff

namespace PDEBase.HamiltonJacobi

/-- **Touching from above by a `C^1` function** (Evans, *Partial Differential Equations*, 2nd ed.,
§10.1.2, Lemma, printed p. 584). -/
theorem exists_contDiff_one_touching_above
    {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Continuous u)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hdu : DifferentiableAt ℝ u x₀) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 v ∧ u x₀ = v x₀ ∧
        ∀ᶠ x in 𝓝[≠] x₀, u x - v x < u x₀ - v x₀ := by
  sorry

/-- **Touching from below by a `C^1` function** (Evans, *Partial Differential Equations*, 2nd ed.,
§10.1.2, Lemma applied to `-u`, printed p. 586). -/
theorem exists_contDiff_one_touching_below
    {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Continuous u)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hdu : DifferentiableAt ℝ u x₀) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 v ∧ u x₀ = v x₀ ∧
        ∀ᶠ x in 𝓝[≠] x₀, u x₀ - v x₀ < u x - v x := by
  sorry

/-- **Viscosity subsolution consistency at points of differentiability**
(subsolution half of Evans, *Partial Differential Equations*, 2nd ed., §10.1.2, Theorem 1,
printed pp. 585–586).

Let `I ⊆ ℝ` be open, and let `u : ℝ × ℝ^d → ℝ` be continuous on `I × ℝ^d` and a viscosity
subsolution of `∂_t u + H(t, x, D_x u) = 0` on `I × ℝ^d`. If `u` is differentiable at `(t₀, x₀)`
with `t₀ ∈ I`, then `∂_t u(t₀, x₀) + H(t₀, x₀, D_x u(t₀, x₀)) ≤ 0`. -/
theorem viscositySubsolution_pde_le_zero_of_differentiableAt
    {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (I ×ˢ Set.univ))
    (hu_sub : IsViscositySubsolution I H u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hdu : DifferentiableAt ℝ u (t₀, x₀)) :
    deriv (fun s => u (s, x₀)) t₀ +
      H t₀ x₀ (fderiv ℝ (fun y => u (t₀, y)) x₀) ≤ 0 := by
  sorry

/-- **Viscosity supersolution consistency at points of differentiability**
(supersolution half of Evans, *Partial Differential Equations*, 2nd ed., §10.1.2, Theorem 1,
printed pp. 585–586).

Let `I ⊆ ℝ` be open, and let `u : ℝ × ℝ^d → ℝ` be continuous on `I × ℝ^d` and a viscosity
supersolution of `∂_t u + H(t, x, D_x u) = 0` on `I × ℝ^d`. If `u` is differentiable at `(t₀, x₀)`
with `t₀ ∈ I`, then `0 ≤ ∂_t u(t₀, x₀) + H(t₀, x₀, D_x u(t₀, x₀))`. -/
theorem viscositySupersolution_pde_ge_zero_of_differentiableAt
    {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (I ×ˢ Set.univ))
    (hu_sup : IsViscositySupersolution I H u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hdu : DifferentiableAt ℝ u (t₀, x₀)) :
    0 ≤ deriv (fun s => u (s, x₀)) t₀ +
      H t₀ x₀ (fderiv ℝ (fun y => u (t₀, y)) x₀) := by
  sorry

/-- **Consistency of viscosity solutions** (Evans, *Partial Differential Equations*, 2nd ed.,
§10.1.2, Theorem 1, printed p. 585).

Let `I ⊆ ℝ` be open (for instance `I = Set.Ioi 0 = (0, ∞)` as in §10.1, or `I = Set.Ioo 0 T` as in
§10.2), and let `u : ℝ × ℝ^d → ℝ` be continuous on `I × ℝ^d` and a viscosity solution of
`∂_t u + H(t, x, D_x u) = 0` on `I × ℝ^d`. If `u` is differentiable at `(t₀, x₀)` with `t₀ ∈ I`,
then `∂_t u(t₀, x₀) + H(t₀, x₀, D_x u(t₀, x₀)) = 0`. Both derivatives are genuine because
`DifferentiableAt ℝ u (t₀, x₀)` implies differentiability in `t` and in `x`. -/
theorem viscositySolution_pde_eq_zero_of_differentiableAt
    {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (I ×ˢ Set.univ))
    (hu_visc : IsViscositySolution I H u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hdu : DifferentiableAt ℝ u (t₀, x₀)) :
    deriv (fun s => u (s, x₀)) t₀ +
      H t₀ x₀ (fderiv ℝ (fun y => u (t₀, y)) x₀) = 0 := by
  sorry

/-- **Consistency of viscosity solutions under smooth (`C^∞`) test functions** (Evans,
*Partial Differential Equations*, 2nd ed., §10.1.2, Theorem 1, printed pp. 585–586). -/
theorem pde_eq_zero_of_contDiffOn_infty_viscosity
    {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =>
        H q.1 q.2.1 q.2.2)
      (I ×ˢ Set.univ ×ˢ Set.univ))
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (I ×ˢ Set.univ))
    (hu_sub : ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiffOn ℝ ∞ φ (I ×ˢ Set.univ) →
      ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
        IsLocalMaxOn (fun p => u p - φ p) (I ×ˢ Set.univ) (t₀, x₀) →
          fderiv ℝ φ (t₀, x₀) (1, 0) +
            H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
              (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) ≤ 0)
    (hu_sup : ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiffOn ℝ ∞ φ (I ×ˢ Set.univ) →
      ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
        IsLocalMinOn (fun p => u p - φ p) (I ×ˢ Set.univ) (t₀, x₀) →
          0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) +
            H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
              (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hdu : DifferentiableAt ℝ u (t₀, x₀)) :
    deriv (fun s => u (s, x₀)) t₀ +
      H t₀ x₀ (fderiv ℝ (fun y => u (t₀, y)) x₀) = 0 := by
  sorry

end PDEBase.HamiltonJacobi
