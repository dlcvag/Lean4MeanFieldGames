/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Constant-coefficient linear transport equation

Solution formulas and uniqueness for the homogeneous and nonhomogeneous constant-coefficient
linear transport equation `u_t + Du(b) = 0` and `u_t + Du(b) = f` on `ℝⁿ`, written
`EuclideanSpace ℝ (Fin n)`, following L. C. Evans, *Partial Differential Equations*, 2nd ed.,
§2.1, pp. 18–19. Here `Du(b)` is the spatial Fréchet derivative applied to `b`, Evans's `b · Du`.
-/

namespace PDEBase.FokkerPlanck

/-- **Evans §2.1.1, equations (2)–(3) (printed p. 18): homogeneous transport solution formula.** -/
theorem transport_homogeneous_solution {n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 1 g) :
    let u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t => g (x - t • b)
    ContDiffOn ℝ 1 (Function.uncurry u) {p | 0 ≤ p.2} ∧
      (∀ x, u x 0 = g x) ∧
      ∀ x, ∀ t : ℝ, 0 < t →
        ∃ (ut : ℝ) (Du : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
          HasDerivAt (fun s => u x s) ut t ∧
          HasFDerivAt (fun y => u y t) Du x ∧
          ut + Du b = 0 := by
  sorry

/-- **Evans §2.1.1, equations (2)–(3) (printed p. 18): uniqueness for the homogeneous transport
equation.** -/
theorem transport_homogeneous_unique {n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_reg : ContDiffOn ℝ 1 (Function.uncurry u) {p | 0 ≤ p.2})
    (hu_init : ∀ x, u x 0 = g x)
    (hu_pde : ∀ x, ∀ t : ℝ, 0 < t →
      ∃ (ut : ℝ) (Du : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
        HasDerivAt (fun s => u x s) ut t ∧
        HasFDerivAt (fun y => u y t) Du x ∧
        ut + Du b = 0) :
    ∀ x, ∀ t : ℝ, 0 ≤ t → u x t = g (x - t • b) := by
  sorry

/-- **Evans §2.1.2, equations (4)–(5) (printed p. 19): nonhomogeneous transport solution
formula.** -/
theorem transport_nonhomogeneous_solution {n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 1 g)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Df : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) {p | 0 ≤ p.2})
    (hf_fderiv : ∀ x, ∀ t : ℝ, 0 ≤ t → HasFDerivAt (fun y => f y t) (Df x t) x)
    (hDf_cont : ContinuousOn (Function.uncurry Df) {p | 0 ≤ p.2}) :
    let u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun x t => g (x - t • b) + ∫ s in (0 : ℝ)..t, f (x + (s - t) • b) s
    ContDiffOn ℝ 1 (Function.uncurry u) {p | 0 ≤ p.2} ∧
      (∀ x, u x 0 = g x) ∧
      ∀ x, ∀ t : ℝ, 0 < t →
        ∃ (ut : ℝ) (Du : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
          HasDerivAt (fun s => u x s) ut t ∧
          HasFDerivAt (fun y => u y t) Du x ∧
          ut + Du b = f x t := by
  sorry

/-- **Evans §2.1.2, equations (4)–(5) (printed p. 19): uniqueness for the nonhomogeneous transport
equation.** -/
theorem transport_nonhomogeneous_unique {n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) {p | 0 ≤ p.2})
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_reg : ContDiffOn ℝ 1 (Function.uncurry u) {p | 0 ≤ p.2})
    (hu_init : ∀ x, u x 0 = g x)
    (hu_pde : ∀ x, ∀ t : ℝ, 0 < t →
      ∃ (ut : ℝ) (Du : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
        HasDerivAt (fun s => u x s) ut t ∧
        HasFDerivAt (fun y => u y t) Du x ∧
        ut + Du b = f x t) :
    ∀ x, ∀ t : ℝ, 0 ≤ t →
      u x t = g (x - t • b) + ∫ s in (0 : ℝ)..t, f (x + (s - t) • b) s := by
  sorry

end PDEBase.FokkerPlanck
