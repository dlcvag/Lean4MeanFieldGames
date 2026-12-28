/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Uniqueness on bounded domains for the heat equation

Uniqueness of classical solutions to the initial/boundary-value problem for the inhomogeneous
heat equation on a bounded open cylinder `U × (0, T]`.
-/

open Set
open scoped BigOperators

namespace PDEBase.Parabolic

/-- **Uniqueness on bounded domains for the heat equation.** Any two classical solutions
`u₁, u₂ ∈ C²₁(U_T) ∩ C(Ū_T)` of `uₜ - Δu = f` in `U_T = U × (0, T]` with the same continuous
parabolic boundary values `g` on `Γ_T = (Ū × {0}) ∪ (∂U × [0, T])` agree on `closure U_T`. -/
theorem heat_uniqueness_bounded {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T)
    {f g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf_cont : ContinuousOn f (U ×ˢ Ioc 0 T))
    (hg_cont : ContinuousOn g (closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T))
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu₁x : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 2 (fun x => u₁ (x, t)) U)
    (hu₁t : ∀ x ∈ U, ContDiffOn ℝ 1 (fun t => u₁ (x, t)) (Ioc 0 T))
    (hu₁x_cont : ∀ i : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fun y => u₁ (y, p.2)) p.1 (EuclideanSpace.single i 1))
        (U ×ˢ Ioc 0 T))
    (hu₁xx_cont : ∀ i j : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fderiv ℝ (fun y => u₁ (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))
        (U ×ˢ Ioc 0 T))
    (hu₁t_cont :
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          derivWithin (fun s => u₁ (p.1, s)) (Ioc 0 T) p.2)
        (U ×ˢ Ioc 0 T))
    (hu₁c : ContinuousOn u₁ (closure (U ×ˢ Ioc 0 T)))
    (hu₂x : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 2 (fun x => u₂ (x, t)) U)
    (hu₂t : ∀ x ∈ U, ContDiffOn ℝ 1 (fun t => u₂ (x, t)) (Ioc 0 T))
    (hu₂x_cont : ∀ i : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fun y => u₂ (y, p.2)) p.1 (EuclideanSpace.single i 1))
        (U ×ˢ Ioc 0 T))
    (hu₂xx_cont : ∀ i j : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fderiv ℝ (fun y => u₂ (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))
        (U ×ˢ Ioc 0 T))
    (hu₂t_cont :
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          derivWithin (fun s => u₂ (p.1, s)) (Ioc 0 T) p.2)
        (U ×ˢ Ioc 0 T))
    (hu₂c : ContinuousOn u₂ (closure (U ×ˢ Ioc 0 T)))
    (hpde₁ : ∀ p ∈ U ×ˢ Ioc 0 T,
      derivWithin (fun s => u₁ (p.1, s)) (Ioc 0 T) p.2 -
        ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u₁ (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = f p)
    (hpde₂ : ∀ p ∈ U ×ˢ Ioc 0 T,
      derivWithin (fun s => u₂ (p.1, s)) (Ioc 0 T) p.2 -
        ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u₂ (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = f p)
    (hbd₁ : ∀ p ∈ closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T, u₁ p = g p)
    (hbd₂ : ∀ p ∈ closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T, u₂ p = g p) :
    ∀ p ∈ closure (U ×ˢ Ioc (0 : ℝ) T), u₁ p = u₂ p := by
  sorry

end PDEBase.Parabolic
