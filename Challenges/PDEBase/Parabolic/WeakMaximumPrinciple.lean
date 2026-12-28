/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Classical weak maximum and comparison principles for second-order parabolic equations

The classical parabolic weak maximum principle (`c = 0`), the weak maximum principle with
nonnegative zeroth-order coefficient (`c ≥ 0`), and the classical parabolic comparison principle
on bounded space-time cylinders `U × (0, T]`, following L. C. Evans,
*Partial Differential Equations*, 2nd ed., §7.1.4, Theorems 8 and 9 (pp. 389–391).
-/

open Set
open scoped BigOperators

namespace PDEBase.Parabolic

/-- **Weak maximum principle for second-order parabolic equations (`c = 0`)**
(Evans, *Partial Differential Equations*, 2nd ed., §7.1.4, Theorem 8, pp. 389–390). -/
theorem weak_maximum_principle {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ}
    {θ : ℝ} (hθ : 0 < θ)
    (ha_cont : ∀ i j, ContinuousOn (fun p => a p i j) (U ×ˢ Ioc 0 T))
    (hb_cont : ∀ i, ContinuousOn (fun p => b p i) (U ×ˢ Ioc 0 T))
    (hsymm : ∀ p ∈ U ×ˢ Ioc 0 T, ∀ i j, a p i j = a p j i)
    (hpar : ∀ p ∈ U ×ˢ Ioc 0 T, ∀ ξ : Fin n → ℝ,
      θ * ∑ i : Fin n, ξ i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 2 (fun x => u (x, t)) U)
    (hut : ∀ x ∈ U, ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (hux_cont : ∀ i : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1))
        (U ×ˢ Ioc 0 T))
    (huxx_cont : ∀ i j : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))
        (U ×ˢ Ioc 0 T))
    (hut_cont :
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2)
        (U ×ˢ Ioc 0 T))
    (huc : ContinuousOn u (closure (U ×ˢ Ioc 0 T))) :
    ((∀ p ∈ U ×ˢ Ioc 0 T,
        derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
          (∑ i : Fin n, ∑ j : Fin n,
            a p i j *
              fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) +
          ∑ i : Fin n,
            b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1) ≤ 0) →
      (∃ q ∈ closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T,
          ∀ p ∈ closure (U ×ˢ Ioc (0 : ℝ) T), u p ≤ u q) ∧
        sSup (u '' closure (U ×ˢ Ioc (0 : ℝ) T)) =
          sSup (u '' (closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T))) ∧
    ((∀ p ∈ U ×ˢ Ioc 0 T,
        0 ≤ derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
          (∑ i : Fin n, ∑ j : Fin n,
            a p i j *
              fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) +
          ∑ i : Fin n,
            b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) →
      (∃ q ∈ closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T,
          ∀ p ∈ closure (U ×ˢ Ioc (0 : ℝ) T), u q ≤ u p) ∧
        sInf (u '' closure (U ×ˢ Ioc (0 : ℝ) T)) =
          sInf (u '' (closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T))) := by
  sorry

/-- **Weak maximum principle for second-order parabolic equations with `c ≥ 0`**
(Evans, *Partial Differential Equations*, 2nd ed., §7.1.4, Theorem 9, pp. 390–391). -/
theorem weak_maximum_principle_nonneg_zeroth_order {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {θ : ℝ} (hθ : 0 < θ)
    (ha_cont : ∀ i j, ContinuousOn (fun p => a p i j) (U ×ˢ Ioc 0 T))
    (hb_cont : ∀ i, ContinuousOn (fun p => b p i) (U ×ˢ Ioc 0 T))
    (hc_cont : ContinuousOn c (U ×ˢ Ioc 0 T))
    (hsymm : ∀ p ∈ U ×ˢ Ioc 0 T, ∀ i j, a p i j = a p j i)
    (hpar : ∀ p ∈ U ×ˢ Ioc 0 T, ∀ ξ : Fin n → ℝ,
      θ * ∑ i : Fin n, ξ i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j)
    (hc_nonneg : ∀ p ∈ U ×ˢ Ioc 0 T, 0 ≤ c p)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 2 (fun x => u (x, t)) U)
    (hut : ∀ x ∈ U, ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (hux_cont : ∀ i : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1))
        (U ×ˢ Ioc 0 T))
    (huxx_cont : ∀ i j : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))
        (U ×ˢ Ioc 0 T))
    (hut_cont :
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2)
        (U ×ˢ Ioc 0 T))
    (huc : ContinuousOn u (closure (U ×ˢ Ioc 0 T))) :
    ((∀ p ∈ U ×ˢ Ioc 0 T,
        derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
          (∑ i : Fin n, ∑ j : Fin n,
            a p i j *
              fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) +
          (∑ i : Fin n,
            b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) +
          c p * u p ≤ 0) →
      (∃ q ∈ closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T,
          ∀ p ∈ closure (U ×ˢ Ioc (0 : ℝ) T), u p ≤ max (u q) 0) ∧
        sSup (u '' closure (U ×ˢ Ioc (0 : ℝ) T)) ≤
          sSup ((fun p => max (u p) 0) ''
            (closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T))) ∧
    ((∀ p ∈ U ×ˢ Ioc 0 T,
        0 ≤ derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
          (∑ i : Fin n, ∑ j : Fin n,
            a p i j *
              fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) +
          (∑ i : Fin n,
            b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) +
          c p * u p) →
      (∃ q ∈ closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T,
          ∀ p ∈ closure (U ×ˢ Ioc (0 : ℝ) T), -max (-u q) 0 ≤ u p) ∧
        -sSup ((fun p => max (-u p) 0) ''
            (closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T)) ≤
          sInf (u '' closure (U ×ˢ Ioc (0 : ℝ) T))) := by
  sorry

/-- **Classical comparison principle for second-order parabolic equations**
(Evans, *Partial Differential Equations*, 2nd ed., §7.1.4, corollary of Theorem 9, pp. 390–391). -/
theorem classical_comparison {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {T : ℝ} (hT : 0 < T)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {θ : ℝ} (hθ : 0 < θ)
    (ha_cont : ∀ i j, ContinuousOn (fun p => a p i j) (U ×ˢ Ioc 0 T))
    (hb_cont : ∀ i, ContinuousOn (fun p => b p i) (U ×ˢ Ioc 0 T))
    (hc_cont : ContinuousOn c (U ×ˢ Ioc 0 T))
    (hsymm : ∀ p ∈ U ×ˢ Ioc 0 T, ∀ i j, a p i j = a p j i)
    (hpar : ∀ p ∈ U ×ˢ Ioc 0 T, ∀ ξ : Fin n → ℝ,
      θ * ∑ i : Fin n, ξ i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j)
    (hc_nonneg : ∀ p ∈ U ×ˢ Ioc 0 T, 0 ≤ c p)
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 2 (fun x => u (x, t)) U)
    (hut : ∀ x ∈ U, ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (hux_cont : ∀ i : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1))
        (U ×ˢ Ioc 0 T))
    (huxx_cont : ∀ i j : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))
        (U ×ˢ Ioc 0 T))
    (hut_cont :
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2)
        (U ×ˢ Ioc 0 T))
    (huc : ContinuousOn u (closure (U ×ˢ Ioc 0 T)))
    (hvx : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 2 (fun x => v (x, t)) U)
    (hvt : ∀ x ∈ U, ContDiffOn ℝ 1 (fun t => v (x, t)) (Ioc 0 T))
    (hvx_cont : ∀ i : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fun y => v (y, p.2)) p.1 (EuclideanSpace.single i 1))
        (U ×ˢ Ioc 0 T))
    (hvxx_cont : ∀ i j : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))
        (U ×ˢ Ioc 0 T))
    (hvt_cont :
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          derivWithin (fun s => v (p.1, s)) (Ioc 0 T) p.2)
        (U ×ˢ Ioc 0 T))
    (hvc : ContinuousOn v (closure (U ×ˢ Ioc 0 T)))
    (hpde : ∀ p ∈ U ×ˢ Ioc 0 T,
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) +
        (∑ i : Fin n,
          b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) +
        c p * u p ≤
      derivWithin (fun s => v (p.1, s)) (Ioc 0 T) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) +
        (∑ i : Fin n,
          b p i * fderiv ℝ (fun y => v (y, p.2)) p.1 (EuclideanSpace.single i 1)) +
        c p * v p)
    (hbd : ∀ p ∈ closure U ×ˢ {(0 : ℝ)} ∪ frontier U ×ˢ Icc (0 : ℝ) T, u p ≤ v p) :
    ∀ p ∈ closure (U ×ˢ Ioc (0 : ℝ) T), u p ≤ v p := by
  sorry

end PDEBase.Parabolic
