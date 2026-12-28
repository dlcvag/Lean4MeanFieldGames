/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: One-Dimensional Sturm–Liouville and Neumann Boundary Value Problems on `(0, 1)`

The Sturm–Liouville Dirichlet problem (weak existence, uniqueness, energy minimization, `H²`
regularity, and classical `C²` regularity) and the homogeneous and inhomogeneous Neumann problems
(weak/strong `H²` existence, uniqueness, energy minimization, and classical `C²` regularity) on
`(0, 1)`, following Brezis (2011), Section 8.4 (printed pp. 223–226).
-/

open MeasureTheory

namespace PDEBase.Elliptic

/-- **Sturm–Liouville Dirichlet Weak Solution** (Brezis, Section 8.4, Example 2, printed
pp. 223–224). Existence, uniqueness, and energy minimization in `H₀¹(0, 1)` for
`-(p u')' + q u = f`, `u(0) = u(1) = 0`. -/
theorem interval_sturm_liouville_dirichlet_weak_solution {p q f : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hp : ContDiff ℝ 1 p) (hp_coer : ∀ x ∈ Set.Icc 0 1, α ≤ p x)
    (hq : ContinuousOn q (Set.Icc 0 1)) (hq_nonneg : ∀ x ∈ Set.Icc 0 1, 0 ≤ q x)
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1))) :
    ∃ u u' : ℝ → ℝ,
      ContinuousOn u (Set.Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
      MemLp u 2 (volume.restrict (Set.Ioo 0 1)) ∧ MemLp u' 2 (volume.restrict (Set.Ioo 0 1)) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x) ∧
      (∀ v v' : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 1) → v 0 = 0 → v 1 = 0 →
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        ((∫ x in (0 : ℝ)..1, p x * u' x * v' x) + (∫ x in (0 : ℝ)..1, q x * u x * v x) =
          ∫ x in (0 : ℝ)..1, f x * v x) ∧
        ((1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (p x * u' x ^ 2 + q x * u x ^ 2)) -
          (∫ x in (0 : ℝ)..1, f x * u x) ≤
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (p x * v' x ^ 2 + q x * v x ^ 2)) -
          (∫ x in (0 : ℝ)..1, f x * v x))) ∧
      (∀ v v' : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 1) → v 0 = 0 → v 1 = 0 →
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        (∀ w w' : ℝ → ℝ,
          ContinuousOn w (Set.Icc 0 1) → w 0 = 0 → w 1 = 0 →
          MemLp w 2 (volume.restrict (Set.Ioo 0 1)) → MemLp w' 2 (volume.restrict (Set.Ioo 0 1)) →
          (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
            ∫ x in (0 : ℝ)..1, w x * deriv φ x = -∫ x in (0 : ℝ)..1, w' x * φ x) →
          (∫ x in (0 : ℝ)..1, p x * v' x * w' x) + (∫ x in (0 : ℝ)..1, q x * v x * w x) =
            ∫ x in (0 : ℝ)..1, f x * w x) →
        (∀ x ∈ Set.Icc 0 1, v x = u x) ∧ v' =ᵐ[volume.restrict (Set.Ioo 0 1)] u') := by
  sorry

/-- **Sturm–Liouville `H²` Regularity** (Brezis, Section 8.4, Example 2, printed p. 224).
Any weak solution `(u, u')` of `-(p u')' + q u = f` satisfies `p u' ∈ H¹(0, 1)` and
`u ∈ H²(0, 1)`. -/
theorem interval_sturm_liouville_dirichlet_h2_regularity {p q f u u' : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hp : ContDiff ℝ 1 p) (hp_coer : ∀ x ∈ Set.Icc 0 1, α ≤ p x)
    (hq : ContinuousOn q (Set.Icc 0 1))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1)))
    (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 1)))
    (hu' : MemLp u' 2 (volume.restrict (Set.Ioo 0 1)))
    (hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x)
    (hu_sol : ∀ v v' : ℝ → ℝ,
      ContinuousOn v (Set.Icc 0 1) → v 0 = 0 → v 1 = 0 →
      MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
      (∫ x in (0 : ℝ)..1, p x * u' x * v' x) + (∫ x in (0 : ℝ)..1, q x * u x * v x) =
        ∫ x in (0 : ℝ)..1, f x * v x) :
    ∃ u₁' flux' u'' : ℝ → ℝ,
      ContinuousOn u₁' (Set.Icc 0 1) ∧
      u' =ᵐ[volume.restrict (Set.Ioo 0 1)] u₁' ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u₁' x * φ x) ∧
      MemLp (fun x => p x * u₁' x) 2 (volume.restrict (Set.Ioo 0 1)) ∧
      MemLp flux' 2 (volume.restrict (Set.Ioo 0 1)) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, (p x * u₁' x) * deriv φ x = -∫ x in (0 : ℝ)..1, flux' x * φ x) ∧
      ((fun x => -flux' x + q x * u x) =ᵐ[volume.restrict (Set.Ioo 0 1)] f) ∧
      MemLp u₁' 2 (volume.restrict (Set.Ioo 0 1)) ∧
      MemLp u'' 2 (volume.restrict (Set.Ioo 0 1)) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, u₁' x * deriv φ x = -∫ x in (0 : ℝ)..1, u'' x * φ x) ∧
      ((fun x => -(deriv p x * u₁' x + p x * u'' x) + q x * u x) =ᵐ[volume.restrict (Set.Ioo 0 1)]
        f) := by
  sorry

/-- **Sturm–Liouville Classical Regularity** (Brezis, Section 8.4, Example 2, printed p. 224).
Existence, weak compatibility, and uniqueness of a classical `C²` solution to
`-(p u')' + q u = f`, `u(0) = u(1) = 0` for continuous `f`. -/
theorem interval_sturm_liouville_dirichlet_classical_regularity {p q f : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hp : ContDiff ℝ 1 p) (hp_coer : ∀ x ∈ Set.Icc 0 1, α ≤ p x)
    (hq : ContinuousOn q (Set.Icc 0 1)) (hq_nonneg : ∀ x ∈ Set.Icc 0 1, 0 ≤ q x)
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ u : ℝ → ℝ,
      ContDiff ℝ 2 u ∧ u 0 = 0 ∧ u 1 = 0 ∧
      (∀ x ∈ Set.Icc 0 1, -deriv (fun y => p y * deriv u y) x + q x * u x = f x) ∧
      (∀ v v' : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 1) → v 0 = 0 → v 1 = 0 →
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        (∫ x in (0 : ℝ)..1, p x * deriv u x * v' x) + (∫ x in (0 : ℝ)..1, q x * u x * v x) =
          ∫ x in (0 : ℝ)..1, f x * v x) ∧
      (∀ w : ℝ → ℝ,
        ContDiff ℝ 2 w → w 0 = 0 → w 1 = 0 →
        (∀ x ∈ Set.Icc 0 1, -deriv (fun y => p y * deriv w y) x + q x * w x = f x) →
        ∀ x ∈ Set.Icc 0 1, w x = u x) := by
  sorry

/-- **Homogeneous Neumann Problem** (Brezis, Section 8.4, Proposition 8.17, printed p. 225).
Existence, weak formulation, energy minimization, and uniqueness in `H²(0, 1)` for
`-u'' + u = f`, `u'(0) = u'(1) = 0`. -/
theorem interval_neumann_homogeneous_solution {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1))) :
    ∃ u u' u'' : ℝ → ℝ,
      ContinuousOn u (Set.Icc 0 1) ∧ ContinuousOn u' (Set.Icc 0 1) ∧ u' 0 = 0 ∧ u' 1 = 0 ∧
      MemLp u 2 (volume.restrict (Set.Ioo 0 1)) ∧
      MemLp u' 2 (volume.restrict (Set.Ioo 0 1)) ∧
      MemLp u'' 2 (volume.restrict (Set.Ioo 0 1)) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, u' x * deriv φ x = -∫ x in (0 : ℝ)..1, u'' x * φ x) ∧
      ((fun x => -u'' x + u x) =ᵐ[volume.restrict (Set.Ioo 0 1)] f) ∧
      (∀ v v' : ℝ → ℝ,
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        ((∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
          ∫ x in (0 : ℝ)..1, f x * v x) ∧
        ((1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (u' x ^ 2 + u x ^ 2)) -
          (∫ x in (0 : ℝ)..1, f x * u x) ≤
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (v' x ^ 2 + v x ^ 2)) -
          (∫ x in (0 : ℝ)..1, f x * v x))) ∧
      (∀ v v' v'' : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 1) → ContinuousOn v' (Set.Icc 0 1) →
        v' 0 = 0 → v' 1 = 0 →
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) →
        MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        MemLp v'' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v' x * deriv φ x = -∫ x in (0 : ℝ)..1, v'' x * φ x) →
        ((fun x => -v'' x + v x) =ᵐ[volume.restrict (Set.Ioo 0 1)] f) →
        (∀ x ∈ Set.Icc 0 1, v x = u x) ∧ (∀ x ∈ Set.Icc 0 1, v' x = u' x) ∧
          v'' =ᵐ[volume.restrict (Set.Ioo 0 1)] u'') := by
  sorry

/-- **Inhomogeneous Neumann Problem** (Brezis, Section 8.4, Proposition 8.18, printed p. 226).
Existence, weak formulation, energy minimization, and uniqueness in `H²(0, 1)` for
`-u'' + u = f`, `u'(0) = α`, `u'(1) = β`. -/
theorem interval_neumann_inhomogeneous_solution (α β : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1))) :
    ∃ u u' u'' : ℝ → ℝ,
      ContinuousOn u (Set.Icc 0 1) ∧ ContinuousOn u' (Set.Icc 0 1) ∧ u' 0 = α ∧ u' 1 = β ∧
      MemLp u 2 (volume.restrict (Set.Ioo 0 1)) ∧
      MemLp u' 2 (volume.restrict (Set.Ioo 0 1)) ∧
      MemLp u'' 2 (volume.restrict (Set.Ioo 0 1)) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, u' x * deriv φ x = -∫ x in (0 : ℝ)..1, u'' x * φ x) ∧
      ((fun x => -u'' x + u x) =ᵐ[volume.restrict (Set.Ioo 0 1)] f) ∧
      (∀ v v' : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 1) →
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        ((∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
          (∫ x in (0 : ℝ)..1, f x * v x) - α * v 0 + β * v 1) ∧
        ((1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (u' x ^ 2 + u x ^ 2)) -
          (∫ x in (0 : ℝ)..1, f x * u x) + α * u 0 - β * u 1 ≤
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (v' x ^ 2 + v x ^ 2)) -
          (∫ x in (0 : ℝ)..1, f x * v x) + α * v 0 - β * v 1)) ∧
      (∀ v v' v'' : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 1) → ContinuousOn v' (Set.Icc 0 1) →
        v' 0 = α → v' 1 = β →
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) →
        MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        MemLp v'' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v' x * deriv φ x = -∫ x in (0 : ℝ)..1, v'' x * φ x) →
        ((fun x => -v'' x + v x) =ᵐ[volume.restrict (Set.Ioo 0 1)] f) →
        (∀ x ∈ Set.Icc 0 1, v x = u x) ∧ (∀ x ∈ Set.Icc 0 1, v' x = u' x) ∧
          v'' =ᵐ[volume.restrict (Set.Ioo 0 1)] u'') := by
  sorry

/-- **Classical Regularity for the Neumann Problem** (Brezis, Section 8.4, Propositions 8.17 and
8.18, printed pp. 225–226). Existence, weak compatibility, and uniqueness of a classical `C²`
solution to `-u'' + u = f`, `u'(0) = α`, `u'(1) = β` for continuous `f`. -/
theorem interval_neumann_classical_regularity (α β : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ u : ℝ → ℝ,
      ContDiff ℝ 2 u ∧ deriv u 0 = α ∧ deriv u 1 = β ∧
      (∀ x ∈ Set.Icc 0 1, -deriv (deriv u) x + u x = f x) ∧
      (∀ v v' : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 1) →
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        (∫ x in (0 : ℝ)..1, deriv u x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
          (∫ x in (0 : ℝ)..1, f x * v x) - α * v 0 + β * v 1) ∧
      (∀ w : ℝ → ℝ,
        ContDiff ℝ 2 w → deriv w 0 = α → deriv w 1 = β →
        (∀ x ∈ Set.Icc 0 1, -deriv (deriv w) x + w x = f x) →
        ∀ x ∈ Set.Icc 0 1, w x = u x) := by
  sorry

end PDEBase.Elliptic
