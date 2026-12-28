/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.WeakMaximumPrinciple

/-!
# Uniqueness on bounded domains for the heat equation

This file proves uniqueness of classical solutions to the initial/boundary-value problem for the
inhomogeneous heat equation on a bounded open cylinder `U_T = U × (0, T]`, deduced from the
parabolic weak maximum/comparison principle in `PDEBase.Parabolic.WeakMaximumPrinciple`
(following L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.3.3, Theorem 5, printed
p. 57).

## Main declarations

* `PDEBase.Parabolic.heat_uniqueness_bounded`: Evans §2.3.3, Theorem 5
  (`Heat-Uniqueness-Bounded-Domain`).
-/

open Set
open scoped BigOperators

namespace PDEBase.Parabolic

/-- **Uniqueness on bounded domains for the heat equation**
(`Heat-Uniqueness-Bounded-Domain`,
L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.3.3, Theorem 5, printed p. 57).
Let `U ⊆ ℝⁿ` (`n > 0`) be a bounded nonempty open set, `T > 0`, `U_T = U × (0, T]`, and
`Γ_T = (Ū × {0}) ∪ (∂U × [0, T])`. Given `f` continuous on `U_T` and `g` continuous on `Γ_T`, any
two solutions `u₁, u₂ ∈ C²₁(U_T) ∩ C(Ū_T)` of `uₜ - Δu = f` in `U_T` with `u = g` on `Γ_T` agree
everywhere on `closure (U × (0, T])`.

Here `C²₁(U_T) ∩ C(Ū_T)` is represented as in `PDEBase.Parabolic.weak_maximum_principle` via
spatial `C²` regularity on `U`, temporal `C¹` regularity on `(0, T]`, joint continuity on `U_T` of
spatial partials up to second order and of `derivWithin · (Ioc 0 T)` (so `uₜ` is well-defined up to
the top face `t = T` without extending past `T`), and continuity on `closure (U × (0, T])`. The
data `f` and `g` are total functions on `ℝⁿ × ℝ` whose values and continuity are only used on
`U_T` and `Γ_T` respectively, which is equivalent to functions defined on those subsets. -/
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
  have _ := hf_cont; have _ := hg_cont
  let a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ :=
    fun _ i j => if i = j then 1 else 0
  let b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ := fun _ _ => 0
  let c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun _ => 0
  have ha_cont : ∀ i j, ContinuousOn (fun p => a p i j) (U ×ˢ Ioc 0 T) :=
    fun _ _ => continuousOn_const
  have hb_cont : ∀ i, ContinuousOn (fun p => b p i) (U ×ˢ Ioc 0 T) :=
    fun _ => continuousOn_const
  have hc_cont : ContinuousOn c (U ×ˢ Ioc 0 T) := continuousOn_const
  have hsymm : ∀ p ∈ U ×ˢ Ioc 0 T, ∀ i j, a p i j = a p j i := by
    intro _ _ i j
    simp [a, eq_comm]
  have hpar : ∀ p ∈ U ×ˢ Ioc 0 T, ∀ ξ : Fin n → ℝ,
      (1 : ℝ) * ∑ i : Fin n, ξ i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j := by
    intro _ _ ξ
    simp [a, sq]
  have hc_nonneg : ∀ p ∈ U ×ˢ Ioc 0 T, 0 ≤ c p := fun _ _ => le_rfl
  have hop_eq : ∀ (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ),
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) +
        (∑ i : Fin n,
          b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) +
        c p * u p =
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) := by
    intro u p
    simp [a, b, c]
  have hle₁₂ := classical_comparison hn hU hUb hUne hT zero_lt_one ha_cont hb_cont hc_cont hsymm
    hpar hc_nonneg hu₁x hu₁t hu₁x_cont hu₁xx_cont hu₁t_cont hu₁c hu₂x hu₂t hu₂x_cont hu₂xx_cont
    hu₂t_cont hu₂c
    (fun p hp => by rw [hop_eq, hop_eq, hpde₁ p hp, hpde₂ p hp])
    (fun p hp => by rw [hbd₁ p hp, hbd₂ p hp])
  have hle₂₁ := classical_comparison hn hU hUb hUne hT zero_lt_one ha_cont hb_cont hc_cont hsymm
    hpar hc_nonneg hu₂x hu₂t hu₂x_cont hu₂xx_cont hu₂t_cont hu₂c hu₁x hu₁t hu₁x_cont hu₁xx_cont
    hu₁t_cont hu₁c
    (fun p hp => by rw [hop_eq, hop_eq, hpde₂ p hp, hpde₁ p hp])
    (fun p hp => by rw [hbd₂ p hp, hbd₁ p hp])
  exact fun p hp => le_antisymm (hle₁₂ p hp) (hle₂₁ p hp)

end PDEBase.Parabolic
