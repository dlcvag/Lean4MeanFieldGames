/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Absolutely continuous curves: interface to TauCeti

Thin interface layer restating, from
`TauCeti/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean`, the facts about
absolutely continuous curves with values in a finite-dimensional space that the library needs:
indefinite integrals are absolutely continuous, the derivative of an absolutely continuous curve is
integrable, and the fundamental theorem of calculus. Nothing is proved here, so library modules use
these facts without importing TauCeti directly.

## Main declarations

* `PDEBase.Interface.absolutelyContinuousOnInterval_intervalIntegral`
* `PDEBase.Interface.intervalIntegrable_deriv_of_absolutelyContinuousOnInterval`
* `PDEBase.Interface.integral_deriv_eq_sub_of_absolutelyContinuousOnInterval`
* `PDEBase.Interface.integral_eq_sub_of_ae_hasDerivAt_of_absolutelyContinuousOnInterval`
-/

open MeasureTheory Set

namespace PDEBase.Interface

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- An indefinite interval integral of an interval integrable curve is absolutely continuous on the
interval, if its base point lies in the interval. -/
theorem absolutelyContinuousOnInterval_intervalIntegral {f : ℝ → F} {a b c : ℝ}
    (hf : IntervalIntegrable f volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun t => ∫ v in c..t, f v) a b :=
  hf.absolutelyContinuousOnInterval_intervalIntegral' hc

/-- The derivative of an absolutely continuous curve is interval integrable. -/
theorem intervalIntegrable_deriv_of_absolutelyContinuousOnInterval {γ : ℝ → F} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) : IntervalIntegrable (deriv γ) volume a b :=
  hγ.intervalIntegrable_deriv_of_finiteDimensional

/-- **The fundamental theorem of calculus** for an absolutely continuous curve. -/
theorem integral_deriv_eq_sub_of_absolutelyContinuousOnInterval {γ : ℝ → F} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) : ∫ t in a..b, deriv γ t = γ b - γ a :=
  hγ.integral_deriv_eq_sub_of_finiteDimensional

/-- The fundamental theorem of calculus for the almost-everywhere derivative `V` of an absolutely
continuous curve. -/
theorem integral_eq_sub_of_ae_hasDerivAt_of_absolutelyContinuousOnInterval {γ V : ℝ → F}
    {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hV : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt γ (V t) t) : ∫ t in a..b, V t = γ b - γ a :=
  hγ.integral_eq_sub_of_ae_hasDerivAt hV

end PDEBase.Interface
