/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-! # Disintegration of finite signed measures

A signed measure on a product admits measurable signed fibres over any sigma-finite
measure dominating its variation marginal. The integrated fibre variation equals the
original total variation. Only the fibre space needs to be standard Borel.
-/

set_option autoImplicit false
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace AnalysisBase.BoundedVariation

/-- Disintegrate a finite signed measure over a sigma-finite measure dominating its
variation marginal. Signed and variation evaluations are measurable, the total fibre
variation is integrable with exactly the original mass, and every measurable rectangle
is reconstructed by integrating its signed fibre evaluations. -/
theorem exists_signed_disintegration
    {T X : Type*} [MeasurableSpace T] [MeasurableSpace X] [StandardBorelSpace T]
    (μ : SignedMeasure (T × X)) (η : Measure X) [SigmaFinite η]
    (hμ : μ.variation.map Prod.snd ≪ η) :
    ∃ ν : X → SignedMeasure T,
      (∀ A, MeasurableSet A → Measurable (fun x => ν x A)) ∧
      (∀ A, MeasurableSet A → Measurable (fun x => (ν x).variation A)) ∧
      (∀ A, MeasurableSet A → Integrable (fun x => ν x A) η) ∧
      Integrable (fun x => (ν x).variation.real univ) η ∧
      (∫ x, (ν x).variation.real univ ∂η) = μ.variation.real univ ∧
      (∀ A B, MeasurableSet A → MeasurableSet B →
        μ (A ×ˢ B) = ∫ x in B, ν x A ∂η) := by
  sorry

end AnalysisBase.BoundedVariation
