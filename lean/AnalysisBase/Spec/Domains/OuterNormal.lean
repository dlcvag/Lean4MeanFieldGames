/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.LipschitzTrace

/-! # The outer unit normal

* `euclidDiv φ`: the Euclidean divergence `∑ᵢ ∂ᵢφᵢ` of a vector field on `ℝ^d`.
* `IsOuterUnitNormal Ω ν`: `ν` is a measurable field on `ℝ^(n+1)`, of unit length almost
  everywhere for the surface measure `AnalysisBase.Sobolev.boundaryMeasure Ω` (the normalized
  `H^n` on `frontier Ω`), for which the divergence theorem `∫_Ω div φ = ∫_∂Ω φ · ν dH^n` holds for
  every compactly supported `C¹` vector field on `ℝ^(n+1)`.

The normal is characterised by the divergence theorem rather than by charts, as in
Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, §4.2 and §5.8, so that the
statements using it don't depend on a parametrisation of the boundary. The surface measure is the
Evans–Gariepy normalization of the Hausdorff measure, without which the divergence theorem would
be off by a constant factor.
-/

set_option autoImplicit false

open MeasureTheory Set AnalysisBase.Sobolev
open scoped ENNReal RealInnerProductSpace

namespace AnalysisBase.Domains

/-- The Euclidean divergence `∑ᵢ ∂ᵢφᵢ` of a vector field. -/
noncomputable def euclidDiv {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, fderiv ℝ (fun y => φ y i) x (EuclideanSpace.single i 1)

/-- `ν` is an outer unit normal of `Ω ⊆ ℝ^(n+1)`: measurable, of unit length almost everywhere
for the surface measure on the boundary, and the divergence theorem holds for every compactly
supported `C¹` field, with the boundary integrand integrable. -/
def IsOuterUnitNormal {n : ℕ} (Ω : Set (Ambient (n + 1)))
    (ν : Ambient (n + 1) → Ambient (n + 1)) : Prop :=
  Measurable ν ∧ (∀ᵐ x ∂boundaryMeasure Ω, ‖ν x‖ = 1) ∧
    ∀ φ : Ambient (n + 1) → Ambient (n + 1), ContDiff ℝ 1 φ → HasCompactSupport φ →
      Integrable (fun x => ⟪φ x, ν x⟫) (boundaryMeasure Ω) ∧
        (∫ x in Ω, euclidDiv φ x) = ∫ x, ⟪φ x, ν x⟫ ∂boundaryMeasure Ω

end AnalysisBase.Domains
