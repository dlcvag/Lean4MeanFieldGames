/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Deformation

/-!
# Challenge: the structure of bounded deformation on an open set

The representation of the symmetric gradient by measures, the kernel of `ε`, and strict
approximation by smooth fields (Temam, *Mathematical Problems in Plasticity*, Chapter II,
§1 and §3).
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- A field has bounded deformation on an open set exactly when its symmetric gradient is
represented by a symmetric family of finite signed measures carried by the set. -/
theorem memBD_iff_exists_hasBDDerivative {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d} :
    MemBD Ω u ↔ ∃ ε : Fin d → Fin d → SignedMeasure (E d), HasBDDerivative Ω u ε := by
  sorry

/-- **The kernel of `ε`.** On a connected open set, an integrable field with zero total
deformation agrees almost everywhere with a rigid displacement. -/
theorem eq_rigid_of_deformationVariation_eq_zero {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hc : IsConnected Ω) {u : E d → E d} (hu : Integrable u (volume.restrict Ω))
    (h0 : deformationVariation Ω u = 0) :
    ∃ r : E d → E d, IsRigidMotion r ∧ u =ᵐ[volume.restrict Ω] r := by
  sorry

/-- **Strict approximation.** Every field of bounded deformation on an open set is the `L¹`
limit of fields smooth on the set whose total deformations converge to its own. -/
theorem bd_smooth_strict_approximation {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d}
    (hu : MemBD Ω u) :
    ∃ v : ℕ → E d → E d,
      (∀ n, MemBD Ω (v n) ∧ ContDiffOn ℝ ∞ (v n) Ω) ∧
      Tendsto (fun n => eLpNorm (v n - u) 1 (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => deformationVariation Ω (v n)) atTop (𝓝 (deformationVariation Ω u)) := by
  sorry

end AnalysisBase.BoundedVariation
