/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Maximum principle and uniqueness for the Cauchy problem of the heat equation

The maximum principle on `ℝⁿ × [0, T]` under quadratic exponential growth and the resulting
Tychonoff-class uniqueness theorem for the Cauchy problem of the inhomogeneous heat equation.
-/

open Set
open scoped BigOperators

namespace PDEBase.Parabolic

/-- **Maximum principle for the Cauchy problem of the heat equation.** A classical solution
`u ∈ C²₁(ℝⁿ × (0, T]) ∩ C(ℝⁿ × [0, T])` of `uₜ - Δu = 0` in `ℝⁿ × (0, T)` with initial data
`u(x, 0) = g(x)` and quadratic exponential upper bound `u(x, t) ≤ A exp(a ‖x‖²)` satisfies
`sup_{ℝⁿ × [0, T]} u = sup_{ℝⁿ} g`, expressed without `Real.sSup` junk values. -/
theorem heat_cauchy_maximum_principle {n : ℕ} (hn : 0 < n)
    {T : ℝ} (hT : 0 < T)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (hux_cont : ∀ i : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1))
        (Set.univ ×ˢ Ioc 0 T))
    (huxx_cont : ∀ i j : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))
        (Set.univ ×ˢ Ioc 0 T))
    (hut_cont :
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2)
        (Set.univ ×ˢ Ioc 0 T))
    (huc : ContinuousOn u (Set.univ ×ˢ Icc 0 T))
    (hpde : ∀ p ∈ Set.univ ×ˢ Ioo 0 T,
      deriv (fun s => u (p.1, s)) p.2 -
        ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = 0)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin n), u (x, 0) = g x)
    {A a : ℝ} (hA : 0 < A) (ha : 0 < a)
    (hgrowth : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc (0 : ℝ) T,
      u (x, t) ≤ A * Real.exp (a * ‖x‖ ^ 2)) :
    (∀ M : ℝ, (∀ x : EuclideanSpace ℝ (Fin n), g x ≤ M) →
        ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, u p ≤ M) ∧
      (BddAbove (u '' (Set.univ ×ˢ Icc (0 : ℝ) T)) ↔ BddAbove (Set.range g)) ∧
      sSup (u '' (Set.univ ×ˢ Icc (0 : ℝ) T)) = sSup (Set.range g) := by
  sorry

/-- **Uniqueness for the Cauchy problem of the heat equation.** Any two classical solutions
`u₁, u₂ ∈ C²₁(ℝⁿ × (0, T]) ∩ C(ℝⁿ × [0, T])` of `uₜ - Δu = f` in `ℝⁿ × (0, T)` with the same
initial data `g` and quadratic exponential growth bounds `|uₖ(x, t)| ≤ Aₖ exp(aₖ ‖x‖²)` agree
everywhere on `ℝⁿ × [0, T]`. -/
theorem heat_cauchy_uniqueness {n : ℕ} (hn : 0 < n)
    {T : ℝ} (hT : 0 < T)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f (Set.univ ×ˢ Icc 0 T))
    (hg_cont : Continuous g)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu₁x : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u₁ (x, t)))
    (hu₁t : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => u₁ (x, t)) (Ioc 0 T))
    (hu₁x_cont : ∀ i : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fun y => u₁ (y, p.2)) p.1 (EuclideanSpace.single i 1))
        (Set.univ ×ˢ Ioc 0 T))
    (hu₁xx_cont : ∀ i j : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fderiv ℝ (fun y => u₁ (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))
        (Set.univ ×ˢ Ioc 0 T))
    (hu₁t_cont :
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          derivWithin (fun s => u₁ (p.1, s)) (Ioc 0 T) p.2)
        (Set.univ ×ˢ Ioc 0 T))
    (hu₁c : ContinuousOn u₁ (Set.univ ×ˢ Icc 0 T))
    (hu₂x : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u₂ (x, t)))
    (hu₂t : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => u₂ (x, t)) (Ioc 0 T))
    (hu₂x_cont : ∀ i : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fun y => u₂ (y, p.2)) p.1 (EuclideanSpace.single i 1))
        (Set.univ ×ˢ Ioc 0 T))
    (hu₂xx_cont : ∀ i j : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fderiv ℝ (fun y => u₂ (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))
        (Set.univ ×ˢ Ioc 0 T))
    (hu₂t_cont :
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          derivWithin (fun s => u₂ (p.1, s)) (Ioc 0 T) p.2)
        (Set.univ ×ˢ Ioc 0 T))
    (hu₂c : ContinuousOn u₂ (Set.univ ×ˢ Icc 0 T))
    (hpde₁ : ∀ p ∈ Set.univ ×ˢ Ioo 0 T,
      deriv (fun s => u₁ (p.1, s)) p.2 -
        ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u₁ (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = f p)
    (hpde₂ : ∀ p ∈ Set.univ ×ˢ Ioo 0 T,
      deriv (fun s => u₂ (p.1, s)) p.2 -
        ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u₂ (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = f p)
    (hinit₁ : ∀ x : EuclideanSpace ℝ (Fin n), u₁ (x, 0) = g x)
    (hinit₂ : ∀ x : EuclideanSpace ℝ (Fin n), u₂ (x, 0) = g x)
    {A₁ a₁ A₂ a₂ : ℝ} (hA₁ : 0 < A₁) (ha₁ : 0 < a₁) (hA₂ : 0 < A₂) (ha₂ : 0 < a₂)
    (hgrowth₁ : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc (0 : ℝ) T,
      |u₁ (x, t)| ≤ A₁ * Real.exp (a₁ * ‖x‖ ^ 2))
    (hgrowth₂ : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc (0 : ℝ) T,
      |u₂ (x, t)| ≤ A₂ * Real.exp (a₂ * ‖x‖ ^ 2)) :
    ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, u₁ p = u₂ p := by
  sorry

end PDEBase.Parabolic
