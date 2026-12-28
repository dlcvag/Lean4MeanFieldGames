/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.DiscountedValue

/-!
# Challenge: bounds and regularity of the discounted value function

Targets from `PDEBase.Control.DiscountedValueRegularity` and `PDEBase.Control.DiscountedValue`, for
Theorem 2.9 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter2-HJ.tex`, lines 322–333). Each statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal

noncomputable section

namespace PDEBase.Control

/-- **Uniform bound on the discounted value function** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, Theorem 2.9, first claim, `chapter2-HJ.tex`, lines 322–325):
under `[Nonempty V]` and trajectory existence `hex`, `|u(x)| ≤ C / λ` for all `x ∈ ℝⁿ`. -/
theorem abs_discountedValue_le {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam C : ℝ} (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hex : ∀ (x : EuclideanSpace ℝ (Fin n)) (v : ℝ → V),
      Measurable v → ∃ y, IsControlledTrajectory b x v y)
    (x : EuclideanSpace ℝ (Fin n)) :
    |discountedValue b lam f x| ≤ C / lam := by
  sorry

/-- **Theorem 2.9(a)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 322–328; proof `appendix-HJ-problems.tex`, lines 356–375):
when `λ > λ₀ ≥ 0`, `discountedValue b lam f` is globally Lipschitz with constant
`C / (λ - λ₀)`. -/
theorem discountedValue_lipschitz_of_gt {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam lam₀ C : ℝ} (hlam₀ : 0 ≤ lam₀) (hlam : lam₀ < lam) (hC : 0 ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ lam₀ * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖)
    (hex : ∀ (x : EuclideanSpace ℝ (Fin n)) (v : ℝ → V),
      Measurable v → ∃ y, IsControlledTrajectory b x v y) :
    LipschitzWith ⟨C / (lam - lam₀), div_nonneg hC (sub_nonneg.mpr hlam.le)⟩
      (discountedValue b lam f) := by
  sorry

/-- **Theorem 2.9(b)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 322–329; proof `appendix-HJ-problems.tex`, lines 377–435):
when `λ = λ₀ > 0`, `discountedValue b lam₀ f` is globally `α`-Hölder continuous for every
`0 < α < 1`, with constant `(2 * C / λ₀) * (1 + 1 / (1 - α))`. -/
theorem discountedValue_holder_of_eq {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam₀ C : ℝ} (hlam₀ : 0 < lam₀) (hC : 0 ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ lam₀ * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖)
    (hex : ∀ (x : EuclideanSpace ℝ (Fin n)) (v : ℝ → V),
      Measurable v → ∃ y, IsControlledTrajectory b x v y)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    HolderWith
      ⟨(2 * C / lam₀) * (1 + 1 / (1 - (α : ℝ))),
        mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC) hlam₀.le)
          (add_nonneg zero_le_one (div_nonneg zero_le_one (sub_nonneg.mpr hα1.le)))⟩
      α (discountedValue b lam₀ f) := by
  sorry

/-- **Theorem 2.9(c)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 322–330; proof `appendix-HJ-problems.tex`, lines 437–463):
when `0 < λ < λ₀`, `discountedValue b lam f` is globally `(λ / λ₀)`-Hölder continuous with
constant `2 * C * (1 / (λ₀ - λ) + 1 / λ)`. -/
theorem discountedValue_holder_of_lt {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam lam₀ C : ℝ} (hlam : 0 < lam) (hlt : lam < lam₀) (hC : 0 ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ lam₀ * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖)
    (hex : ∀ (x : EuclideanSpace ℝ (Fin n)) (v : ℝ → V),
      Measurable v → ∃ y, IsControlledTrajectory b x v y) :
    HolderWith
      ⟨2 * C * (1 / (lam₀ - lam) + 1 / lam),
        mul_nonneg (mul_nonneg zero_le_two hC)
          (add_nonneg (div_nonneg zero_le_one (sub_nonneg.mpr hlt.le))
            (div_nonneg zero_le_one hlam.le))⟩
      ⟨lam / lam₀, div_nonneg hlam.le (hlam.trans hlt).le⟩
      (discountedValue b lam f) := by
  sorry

/-- **Theorem 2.9 (concluding remark)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, line 332):
for any `λ > 0` and `λ₀ ≥ 0`, `discountedValue b lam f` is uniformly continuous on `ℝⁿ`. -/
theorem discountedValue_uniformContinuous {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam lam₀ C : ℝ} (hlam : 0 < lam) (hlam₀ : 0 ≤ lam₀) (hC : 0 ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ lam₀ * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖)
    (hex : ∀ (x : EuclideanSpace ℝ (Fin n)) (v : ℝ → V),
      Measurable v → ∃ y, IsControlledTrajectory b x v y) :
    UniformContinuous (discountedValue b lam f) := by
  sorry

/-- **Uniform bound on the discounted value function**, in the book's form (Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, Theorem 2.9, first claim, `chapter2-HJ.tex`, lines 322–325,
under the assumptions of lines 51–64 and 117–124): if `V` is a nonempty compact metric space, `b` is
continuous, bounded by `C` and `C`-Lipschitz in `x`, and `f` is continuous and bounded by `C`, then
`|u(x)| ≤ C / λ` for all `x ∈ ℝⁿ`. The book also assumes `f` Lipschitz, which is not needed. -/
theorem abs_discountedValue_le_of_compact {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam C : ℝ} (hlam : 0 < lam)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ C * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (x : EuclideanSpace ℝ (Fin n)) :
    |discountedValue b lam f x| ≤ C / lam := by
  sorry

/-- **Theorem 2.9(a)**, in the book's form (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 322–328, under the assumptions of lines 51–64 and
117–124): if `V` is a nonempty compact metric space, `b` is continuous, bounded by `C` and
`λ₀`-Lipschitz in `x`, `f` is continuous, bounded by `C` and `C`-Lipschitz in `x`, and
`λ > λ₀ ≥ 0`, then `u` is `C / (λ - λ₀)`-Lipschitz. -/
theorem discountedValue_lipschitz_of_gt_of_compact {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam lam₀ C : ℝ} (hlam₀ : 0 ≤ lam₀) (hlam : lam₀ < lam) (hC : 0 ≤ C)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ lam₀ * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖) :
    LipschitzWith ⟨C / (lam - lam₀), div_nonneg hC (sub_nonneg.mpr hlam.le)⟩
      (discountedValue b lam f) := by
  sorry

/-- **Theorem 2.9(b)**, in the book's form (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 322–329, under the assumptions of lines 51–64 and
117–124): with `V`, `b` and `f` as in `discountedValue_lipschitz_of_gt_of_compact` and
`λ = λ₀ > 0`, `u` is `α`-Hölder for every `0 < α < 1`, with constant
`(2 * C / λ₀) * (1 + 1 / (1 - α))`. -/
theorem discountedValue_holder_of_eq_of_compact {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam₀ C : ℝ} (hlam₀ : 0 < lam₀) (hC : 0 ≤ C)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ lam₀ * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    HolderWith
      ⟨(2 * C / lam₀) * (1 + 1 / (1 - (α : ℝ))),
        mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC) hlam₀.le)
          (add_nonneg zero_le_one (div_nonneg zero_le_one (sub_nonneg.mpr hα1.le)))⟩
      α (discountedValue b lam₀ f) := by
  sorry

/-- **Theorem 2.9(c)**, in the book's form (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 322–330, under the assumptions of lines 51–64 and
117–124): with `V`, `b` and `f` as in `discountedValue_lipschitz_of_gt_of_compact` and
`0 < λ < λ₀`, `u` is `(λ / λ₀)`-Hölder with constant `2 * C * (1 / (λ₀ - λ) + 1 / λ)`. -/
theorem discountedValue_holder_of_lt_of_compact {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam lam₀ C : ℝ} (hlam : 0 < lam) (hlt : lam < lam₀) (hC : 0 ≤ C)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ lam₀ * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖) :
    HolderWith
      ⟨2 * C * (1 / (lam₀ - lam) + 1 / lam),
        mul_nonneg (mul_nonneg zero_le_two hC)
          (add_nonneg (div_nonneg zero_le_one (sub_nonneg.mpr hlt.le))
            (div_nonneg zero_le_one hlam.le))⟩
      ⟨lam / lam₀, div_nonneg hlam.le (hlam.trans hlt).le⟩ (discountedValue b lam f) := by
  sorry

/-- **Theorem 2.9 (concluding remark)**, in the book's form (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, `chapter2-HJ.tex`, line 332, under the assumptions of lines 51–64 and
117–124): with `V`, `b` and `f` as in `discountedValue_lipschitz_of_gt_of_compact`, for every
`λ > 0` the value function is uniformly continuous on `ℝⁿ`. -/
theorem discountedValue_uniformContinuous_of_compact {n : ℕ} {V : Type*}
    [Nonempty V] [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {lam lam₀ C : ℝ} (hlam : 0 < lam) (hlam₀ : 0 ≤ lam₀) (hC : 0 ≤ C)
    (hb_cont : Continuous (Function.uncurry b))
    (hb_bound : ∀ z a, ‖b z a‖ ≤ C)
    (hb_lip : ∀ z₁ z₂ a, ‖b z₁ a - b z₂ a‖ ≤ lam₀ * ‖z₁ - z₂‖)
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_bound : ∀ z a, |f z a| ≤ C)
    (hf_lip : ∀ z₁ z₂ a, |f z₁ a - f z₂ a| ≤ C * ‖z₁ - z₂‖) :
    UniformContinuous (discountedValue b lam f) := by
  sorry

end PDEBase.Control

end
