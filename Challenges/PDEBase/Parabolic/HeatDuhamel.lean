/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Parabolic.Heat

/-!
# Challenge: Duhamel's formula for the nonhomogeneous heat equation

Target for `PDEBase.Parabolic.HeatDuhamel` (Evans, §2.3.1, Theorem 2, p. 50): Duhamel's formula
solves the nonhomogeneous heat equation with zero initial data.
-/

namespace PDEBase.Parabolic

open MeasureTheory Real Set Filter Topology Metric intervalIntegral
open scoped BigOperators RealInnerProductSpace

/-- **Solution of the nonhomogeneous initial-value problem for the heat equation
(Duhamel's principle)** (L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.3.1,
Theorem 2, p. 50).

Assume `f ∈ C²₁(ℝⁿ × [0, ∞))` has compact support in `ℝⁿ × [0, ∞)`, and define
`u = heatDuhamel f` by
`u(x, t) = ∫₀ᵗ ∫_{ℝⁿ} Φ(x - y, t - s) f(y, s) dy ds`. Then:
1. For every `x ∈ ℝⁿ`, `t > 0`, and `s ∈ (0, t)`, `y ↦ Φ(x - y, t - s) f(y, s)` is Bochner
   integrable on `ℝⁿ`, and `s ↦ ∫_{ℝⁿ} Φ(x - y, t - s) f(y, s) dy` is interval integrable on
   `[0, t]`.
2. (i) `u ∈ C²₁(ℝⁿ × (0, ∞))`: `x ↦ u(x, t)` is `C²` on `ℝⁿ` for each `t > 0`, `t ↦ u(x, t)` is
   `C¹` on `(0, ∞)` for each `x ∈ ℝⁿ`, and `u`, `u_{x_i}`, `u_{x_i x_j}`, and `u_t` are jointly
   continuous on `ℝⁿ × (0, ∞)`.
3. (ii) `u_t(x, t) - Δu(x, t) = f(x, t)` for every `x ∈ ℝⁿ` and `t > 0`.
4. (iii) `lim_{(x, t) → (x⁰, 0), t > 0} u(x, t) = 0` for every `x⁰ ∈ ℝⁿ`. -/
theorem heatDuhamel_nonhomogeneous_problem {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hfx : ∀ t : ℝ, 0 ≤ t → ContDiff ℝ 2 (fun x => f x t))
    (hft : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => f x t) (Ici 0))
    (hf_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => f p.1 p.2) {p | 0 ≤ p.2})
    (hfx_cont : ∀ i : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fun y => f y p.2) p.1 (EuclideanSpace.single i 1))
        {p | 0 ≤ p.2})
    (hfxx_cont : ∀ i j : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fderiv ℝ (fun y => f y p.2)) p.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        {p | 0 ≤ p.2})
    (hft_cont :
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          derivWithin (fun s => f p.1 s) (Ici 0) p.2)
        {p | 0 ≤ p.2})
    (hsupp : IsCompact (closure {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ p.2 ∧ f p.1 p.2 ≠ 0})) :
    (∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 < t →
      (∀ s ∈ Ioo 0 t,
        Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
          heatKernel n (x - y) (t - s) * f y s) volume) ∧
      IntervalIntegrable
        (fun s => ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n (x - y) (t - s) * f y s)
        volume 0 t) ∧
    ((∀ t : ℝ, 0 < t → ContDiff ℝ 2 (fun x => heatDuhamel f x t)) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => heatDuhamel f x t) (Ioi 0)) ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatDuhamel f p.1 p.2)
        {p | 0 < p.2} ∧
      (∀ i : Fin n,
        ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
            fderiv ℝ (fun y => heatDuhamel f y p.2) p.1 (EuclideanSpace.single i 1))
          {p | 0 < p.2}) ∧
      (∀ i j : Fin n,
        ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
            fderiv ℝ (fderiv ℝ (fun y => heatDuhamel f y p.2)) p.1
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          {p | 0 < p.2}) ∧
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          deriv (fun s => heatDuhamel f p.1 s) p.2)
        {p | 0 < p.2}) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 < t →
      deriv (fun s => heatDuhamel f x s) t -
        ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => heatDuhamel f y t)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = f x t) ∧
    (∀ x₀ : EuclideanSpace ℝ (Fin n),
      Tendsto (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatDuhamel f p.1 p.2)
        (𝓝[{p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2}] (x₀, 0)) (𝓝 0)) := by
  sorry

end PDEBase.Parabolic
