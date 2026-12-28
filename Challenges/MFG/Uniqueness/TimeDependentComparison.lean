/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import AnalysisBase.Spec.Sobolev.Cylinder
import MFG.Spec.Uniqueness.Basic
import MFG.Spec.FiniteState.Basic

/-!
# Challenge: First-order classical HJB comparison and uniqueness on the periodic cylinder

Targets from `MFG.Uniqueness.TimeDependentComparison`, with statements copied verbatim. Every
definition used is in `Spec/`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace MFG.Uniqueness

/-- **Classical comparison principle for first-order terminal-value HJB equations on the periodic
cylinder** (Evans, *Partial Differential Equations*, 2nd ed., §10.2 Lemma, printed p. 586, and
§10.3.3 Remark (iii), printed p. 597; first-order case of Gomes–Pimentel–Voskanyan 2016,
Proposition 3.1, printed p. 19): if `u₁, u₂ : C1PeriodicTest d` satisfy
`-∂_t u₁ + H(t, x, Du₁) ≤ -∂_t u₂ + H(t, x, Du₂)` on `[0, T] × 𝕋^d` and `u₁(T, ·) ≤ u₂(T, ·)`,
then `u₁ ≤ u₂` on `[0, T] × 𝕋^d`. -/
theorem cylinder_firstOrder_hjb_comparison {d : ℕ} {T : ℝ} (hT : 0 < T)
    (H : ℝ × UnitAddTorus (Fin d) → (Fin d → ℝ) → ℝ)
    (u₁ u₂ : C1PeriodicTest d)
    (hsub : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      -u₁.timeDeriv (t, x) + H (t, x) (fun i => u₁.spaceDeriv i (t, x)) ≤
        -u₂.timeDeriv (t, x) + H (t, x) (fun i => u₂.spaceDeriv i (t, x)))
    (hT_le : ∀ x : UnitAddTorus (Fin d), u₁.toCylinder (T, x) ≤ u₂.toCylinder (T, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      u₁.toCylinder (t, x) ≤ u₂.toCylinder (t, x) := by
  sorry

/-- **Uniqueness of classical solutions to first-order terminal-value HJB equations on the periodic
cylinder** (Evans, *Partial Differential Equations*, 2nd ed., §10.2, printed p. 586):
any two `C1PeriodicTest d` solutions of `-∂_t u + H(t, x, Du) = 0` on `[0, T] × 𝕋^d` with matching
terminal values at `t = T` coincide throughout `[0, T] × 𝕋^d`. -/
theorem cylinder_firstOrder_hjb_unique {d : ℕ} {T : ℝ} (hT : 0 < T)
    (H : ℝ × UnitAddTorus (Fin d) → (Fin d → ℝ) → ℝ)
    (u₁ u₂ : C1PeriodicTest d)
    (heq₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      -u₁.timeDeriv (t, x) + H (t, x) (fun i => u₁.spaceDeriv i (t, x)) = 0)
    (heq₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      -u₂.timeDeriv (t, x) + H (t, x) (fun i => u₂.spaceDeriv i (t, x)) = 0)
    (hT_eq : ∀ x : UnitAddTorus (Fin d), u₁.toCylinder (T, x) = u₂.toCylinder (T, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      u₁.toCylinder (t, x) = u₂.toCylinder (t, x) := by
  sorry

/-- **Comparison principle for classical second-order terminal-value HJB equations on the periodic
cylinder** (Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems*, 2016,
Proposition 3.1, printed p. 19; generalized to time-dependent `H(t, x, p)` and `ν ≥ 0`):
if `u₁, u₂` are `C²` on `ℝ × ℝ^d`, spatially `ℤ^d`-periodic on `[0, T]`, satisfy
`-∂_t u₁ - ν Δu₁ + H(t, x, Du₁) ≤ -∂_t u₂ - ν Δu₂ + H(t, x, Du₂)` on `[0, T) × ℝ^d`, and satisfy
`u₁(T, ·) ≤ u₂(T, ·)`, then `u₁ ≤ u₂` on `[0, T] × ℝ^d`. -/
theorem periodic_secondOrder_hjb_comparison {d : ℕ} {T ν : ℝ} (hT : 0 < T) (hν : 0 ≤ ν)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu₁_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (u₁ t))
    (hu₂_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (u₂ t))
    (hu₁_reg : ContDiff ℝ 2 (Function.uncurry u₁))
    (hu₂_reg : ContDiff ℝ 2 (Function.uncurry u₂))
    (hsub : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => u₁ s x) t - ν * spatialLaplacian (u₁ t) x +
          H t x (spatialGrad (u₁ t) x) ≤
        -deriv (fun s => u₂ s x) t - ν * spatialLaplacian (u₂ t) x +
          H t x (spatialGrad (u₂ t) x))
    (hT_le : ∀ x : EuclideanSpace ℝ (Fin d), u₁ T x ≤ u₂ T x) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), u₁ t x ≤ u₂ t x := by
  sorry

/-- **Uniqueness of classical solutions to second-order terminal-value HJB equations on the periodic
cylinder** (corollary of Gomes, Pimentel, and Voskanyan 2016, Proposition 3.1, printed p. 19):
for `ν ≥ 0`, any two spatially periodic `C²` solutions of `-∂_t u - ν Δu + H(t, x, Du) = V(t, x)`
on `[0, T) × ℝ^d` with matching terminal data at `t = T` coincide throughout `[0, T] × ℝ^d`. -/
theorem periodic_secondOrder_hjb_unique {d : ℕ} {T ν : ℝ} (hT : 0 < T) (hν : 0 ≤ ν)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (V u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu₁_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (u₁ t))
    (hu₂_per : ∀ t ∈ Icc (0 : ℝ) T, IsPeriodic (u₂ t))
    (hu₁_reg : ContDiff ℝ 2 (Function.uncurry u₁))
    (hu₂_reg : ContDiff ℝ 2 (Function.uncurry u₂))
    (heq₁ : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => u₁ s x) t - ν * spatialLaplacian (u₁ t) x +
        H t x (spatialGrad (u₁ t) x) = V t x)
    (heq₂ : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => u₂ s x) t - ν * spatialLaplacian (u₂ t) x +
        H t x (spatialGrad (u₂ t) x) = V t x)
    (hT_eq : ∀ x : EuclideanSpace ℝ (Fin d), u₁ T x = u₂ T x) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), u₁ t x = u₂ t x := by
  sorry

end MFG.Uniqueness
