/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-!
# Lower semicontinuity of variation and smooth L¹ approximation

Lower semicontinuity of the divergence-test variation under local L¹ convergence
(Evans–Gariepy, revised edition, §5.2.1, Theorem 5.2, p. 199), the upper bound of the
variation of a C¹ function by its integrated gradient norm (§5.1, p. 197), and the L¹ part of
smooth approximation (§5.2.2, Theorem 5.3, pp. 199–200), without variation convergence.
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

/-- Variation is lower semicontinuous under local L¹ convergence on an open set. -/
theorem variation_lowerSemicontinuous {d : ℕ} {Ω : Set (E d)} (_hΩ : IsOpen Ω)
    {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (hu : ∀ n, MemBV Ω (u n)) (hv : LocallyIntegrableOn v Ω)
    (hconv : ∀ K : Set (E d), IsCompact K → K ⊆ Ω →
      Tendsto (fun n => eLpNorm (u n - v) 1 (volume.restrict K)) atTop (𝓝 0)) :
    variation Ω v ≤ Filter.liminf (fun n => variation Ω (u n)) atTop := by
  sorry

/-- For a C¹ function, the divergence-test variation is bounded by its integrated gradient norm. -/
theorem variation_le_lintegral_fderiv_norm {d : ℕ} {Ω : Set (E d)}
    (hΩ : IsOpen Ω) {u : E d → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
    variation Ω u ≤ ∫⁻ x in Ω, ENNReal.ofReal ‖fderiv ℝ u x‖ := by
  sorry

/-- Smooth BV approximation in L¹, without an assertion about convergence of variation. -/
theorem smooth_l1_approximation {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : MemBV Ω u) :
    ∃ v : ℕ → E d → ℝ,
      (∀ n, MemBV Ω (v n) ∧ ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (v n) Ω) ∧
      Tendsto (fun n => eLpNorm (v n - u) 1 (volume.restrict Ω)) atTop (𝓝 0) := by
  sorry

end AnalysisBase.BoundedVariation
