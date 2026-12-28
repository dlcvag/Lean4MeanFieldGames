/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Parabolic.Heat

/-!
# Challenge: The heat kernel and the Cauchy problem for the heat equation

Targets for `PDEBase.Parabolic.HeatCauchy` (Evans, §2.3.1, pp. 45–50): the heat kernel is positive,
integrable, smooth and solves the heat equation; and the convolution of a bounded continuous
initial datum with it solves the Cauchy problem.
-/

namespace PDEBase.Parabolic

open MeasureTheory Real Set Filter Topology Metric
open scoped BigOperators RealInnerProductSpace

/-- `Φ(x, t) > 0` for every `x ∈ ℝⁿ` and `t > 0`. -/
theorem heatKernel_pos {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    0 < heatKernel n x t := by
  sorry

/-- `Φ(x, t) ≥ 0` for every `x ∈ ℝⁿ` and `t > 0`. -/
theorem heatKernel_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    0 ≤ heatKernel n x t := by
  sorry

/-- `x ↦ Φ(x, t)` is Bochner integrable on `ℝⁿ` for every `t > 0`. -/
theorem integrable_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => heatKernel n x t) volume := by
  sorry

/-- **Evans §2.3.1 (p. 46).** The fundamental solution `Φ` is smooth (`C^∞`) on the open upper
half-space `ℝⁿ × (0, ∞)`. -/
theorem heatKernel_contDiffOn {n : ℕ} :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatKernel n p.1 p.2)
      {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} := by
  sorry

/-- **Evans §2.3.1 (p. 46).** The fundamental solution `Φ` satisfies the homogeneous heat equation
`Φ_t(x, t) - ΔΦ(x, t) = 0` for every `x ∈ ℝⁿ` and `t > 0`. -/
theorem heatKernel_heat_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    deriv (fun s => heatKernel n x s) t -
      ∑ i : Fin n,
        fderiv ℝ (fderiv ℝ (fun y => heatKernel n y t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 := by
  sorry

/-- For `g ∈ C(ℝⁿ) ∩ L^∞(ℝⁿ)`, the convolution integrand `y ↦ Φ(x - y, t) g(y)` is Bochner
integrable on `ℝⁿ` for every `x ∈ ℝⁿ` and `t > 0`. -/
theorem heatCauchy_integrable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (hgb : MemLp g ⊤ volume)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) => heatKernel n (x - y) t * g y) volume := by
  sorry

/-- **Evans §2.3.1, Theorem 1 (i) (p. 47).** For `g ∈ C(ℝⁿ) ∩ L^∞(ℝⁿ)`, the heat-kernel
convolution `u = heatCauchy g` is smooth (`C^∞`) on `ℝⁿ × (0, ∞)`. -/
theorem heatCauchy_contDiffOn {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (hgb : MemLp g ⊤ volume) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatCauchy g p.1 p.2)
      {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} := by
  sorry

/-- **Evans §2.3.1, Theorem 1 (ii) (p. 47).** For `g ∈ C(ℝⁿ) ∩ L^∞(ℝⁿ)`, `u = heatCauchy g` solves
the homogeneous heat equation `u_t(x, t) - Δu(x, t) = 0` for every `x ∈ ℝⁿ` and `t > 0`. -/
theorem heatCauchy_heat_eq {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (hgb : MemLp g ⊤ volume)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    deriv (fun s => heatCauchy g x s) t -
      ∑ i : Fin n,
        fderiv ℝ (fderiv ℝ (fun y => heatCauchy g y t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 := by
  sorry

/-- **Evans §2.3.1, Theorem 1 (iii) (p. 47).** For `g ∈ C(ℝⁿ) ∩ L^∞(ℝⁿ)` and each `x⁰ ∈ ℝⁿ`,
`heatCauchy g x t → g(x⁰)` as `(x, t) → (x⁰, 0)` with `t > 0`. -/
theorem heatCauchy_tendsto {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (hgb : MemLp g ⊤ volume) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatCauchy g p.1 p.2)
      (𝓝[{p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2}] (x₀, 0)) (𝓝 (g x₀)) := by
  sorry

/-- **Solution of the homogeneous initial-value problem for the heat equation**
(L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.3.1, Theorem 1, p. 47).

Assume `g ∈ C(ℝⁿ) ∩ L^∞(ℝⁿ)` and define `u = heatCauchy g` by
`u(x, t) = ∫_{ℝⁿ} Φ(x - y, t) g(y) dy`. Then:
1. For every `x ∈ ℝⁿ` and `t > 0`, `y ↦ Φ(x - y, t) g(y)` is Bochner integrable on `ℝⁿ`.
2. (i) `u ∈ C^∞(ℝⁿ × (0, ∞))`.
3. (ii) `u_t(x, t) - Δu(x, t) = 0` for every `x ∈ ℝⁿ` and `t > 0`.
4. (iii) `lim_{(x, t) → (x⁰, 0), t > 0} u(x, t) = g(x⁰)` for every `x⁰ ∈ ℝⁿ`. -/
theorem heatCauchy_initial_value_problem {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (hgb : MemLp g ⊤ volume) :
    (∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 < t →
      Integrable (fun y : EuclideanSpace ℝ (Fin n) => heatKernel n (x - y) t * g y) volume) ∧
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatCauchy g p.1 p.2)
      {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} ∧
    (∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 < t →
      deriv (fun s => heatCauchy g x s) t -
        ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => heatCauchy g y t)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0) ∧
    (∀ x₀ : EuclideanSpace ℝ (Fin n),
      Tendsto (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatCauchy g p.1 p.2)
        (𝓝[{p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2}] (x₀, 0)) (𝓝 (g x₀))) := by
  sorry

end PDEBase.Parabolic
