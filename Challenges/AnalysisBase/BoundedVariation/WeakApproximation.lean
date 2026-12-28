/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-! # Challenge: Weak convergence of derivatives under strict BV convergence -/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

/-- Strict BV convergence implies convergence of derivative-measure pairings against every
continuous compactly supported vector field on the ambient Euclidean space. -/
theorem strict_convergence_weak_derivatives {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : ℕ → E d → ℝ} {v : E d → ℝ}
    {Du : ℕ → VectorMeasure (E d) (E d)} {Dv : VectorMeasure (E d) (E d)}
    (hu : ∀ k, HasBVGradient Ω (u k) (Du k)) (hv : HasBVGradient Ω v Dv)
    (hL1 : Tendsto (fun k => eLpNorm (u k - v) 1 (volume.restrict Ω)) atTop (𝓝 0))
    (hvar : Tendsto (fun k => variation Ω (u k)) atTop (𝓝 (variation Ω v)))
    {φ : E d → E d} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    (∀ k, (Du k).Integrable φ) ∧ Dv.Integrable φ ∧
      Tendsto (fun k => ∫ᵛ x, φ x ∂[innerSL ℝ; Du k]) atTop
        (𝓝 (∫ᵛ x, φ x ∂[innerSL ℝ; Dv])) := by
  sorry

end AnalysisBase.BoundedVariation
