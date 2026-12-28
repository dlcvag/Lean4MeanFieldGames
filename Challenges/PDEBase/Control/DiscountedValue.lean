/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.DiscountedValue

/-!
# Challenge: dynamic programming for the discounted value function

Targets from `PDEBase.Control.DiscountedValue`, for Theorem 2.6 of Hung V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications* (`chapter2-HJ.tex`, lines 222–228). Each statement is the
proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology

noncomputable section

namespace PDEBase.Control

/-- **Dynamic Programming Principle (DPP)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Theorem 2.6, label `DPP`, `chapter2-HJ.tex`, lines 222–228; proof lines 230–301):

Under `[Nonempty V]`, `λ > 0`, continuous bounded running cost `|f| ≤ C`, and
trajectory existence `hex`, for every `x ∈ ℝⁿ` and `t ≥ 0` (in particular `t > 0`),
`u(x) = inf_{(v, y)} (∫₀ᵗ e^{-λs} f(y(s), v(s)) ds + e^{-λt} u(y(t)))`. -/
theorem discountedValue_dpp {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam C : ℝ} (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hex : ∀ (x : EuclideanSpace ℝ (Fin n)) (v : ℝ → V),
      Measurable v → ∃ y, IsControlledTrajectory b x v y)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    discountedValue b lam f x =
      sInf {r : ℝ | ∃ (v : ℝ → V) (y : ℝ → EuclideanSpace ℝ (Fin n)),
        Measurable v ∧ IsControlledTrajectory b x v y ∧
        r = (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y s) (v s)) +
            Real.exp (-lam * t) * discountedValue b lam f (y t)} := by
  sorry

/-- **Dynamic Programming Principle (DPP)**, in the book's form (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, Theorem 2.6, label `DPP`, `chapter2-HJ.tex`, lines 222–228; proof lines
230–301, under the assumptions of lines 51–64 and 117–124): if `V` is a nonempty compact metric
space, `b` is continuous, bounded by `C` and `C`-Lipschitz in `x`, `f` is continuous and bounded
by `C`, and `λ > 0`, then for every `x ∈ ℝⁿ` and `t ≥ 0` (in particular `t > 0`),
`u(x) = inf_{(v, y)} (∫₀ᵗ e^{-λs} f(y(s), v(s)) ds + e^{-λt} u(y(t)))`. The book also assumes `f`
Lipschitz, which is not needed. -/
theorem discountedValue_dpp_of_compact {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam C : ℝ} (hlam : 0 < lam)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    discountedValue b lam f x =
      sInf {r : ℝ | ∃ (v : ℝ → V) (y : ℝ → EuclideanSpace ℝ (Fin n)),
        Measurable v ∧ IsControlledTrajectory b x v y ∧
        r = (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * f (y s) (v s)) +
            Real.exp (-lam * t) * discountedValue b lam f (y t)} := by
  sorry

end PDEBase.Control

end
