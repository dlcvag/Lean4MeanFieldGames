/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Convolution on the torus with continuous and smooth kernels

The product integrability is the Fubini step in the proof of Brezis, Theorem 4.15,
pp. 104–105. Continuity and smoothness of the convolution are compact-torus counterparts of
Brezis, Propositions 4.19 and 4.20, pp. 106–107. The kernels are periodic and the input is a
native Haar `Lp` class, so no global integrability of a periodic Euclidean lift is assumed.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal Convolution ContDiff

namespace AnalysisBase.Sobolev.TorusDensity

open AnalysisBase.Domains

/-- Continuous kernels and native `Lp` representatives give an integrable convolution
integrand on the product torus. In particular, Fubini applies to its two integrals. -/
theorem integrable_convolution_prod {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {κ : UnitAddTorus (Fin d) → ℝ} (hκ : Continuous κ)
    (u : Lp ℝ p (torusMeasure d)) :
    Integrable (fun z : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      κ z.1 * u (z.2 - z.1)) ((torusMeasure d).prod (torusMeasure d)) := by
  sorry

/-- Convolution with a continuous kernel exists everywhere and is continuous, even
when the input is only an `Lp` class. -/
theorem continuous_convolution {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {κ : UnitAddTorus (Fin d) → ℝ} (hκ : Continuous κ)
    (u : Lp ℝ p (torusMeasure d)) :
    ConvolutionExists κ (u : _ → ℝ) (ContinuousLinearMap.lsmul ℝ ℝ) (torusMeasure d) ∧
      Continuous (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, torusMeasure d] (u : _ → ℝ)) := by
  sorry

/-- A smooth periodic kernel smooths every native `Lp` class: the Euclidean lift of the
convolution is globally smooth. -/
theorem contDiff_convolution_lift {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : SmoothPeriodic d) (u : Lp ℝ p (torusMeasure d)) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) =>
      (φ.toTorus ⋆[ContinuousLinearMap.lsmul ℝ ℝ, torusMeasure d] (u : _ → ℝ))
        (torusQuotient d x)) := by
  sorry

end AnalysisBase.Sobolev.TorusDensity
