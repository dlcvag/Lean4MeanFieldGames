/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-!
# Smooth strict approximation and the variation of a C¹ function

Strict approximation of a BV function by functions smooth on the open set (Evans–Gariepy,
revised edition, §5.2.2, Theorem 5.3, pp. 199–202), and the identity of the variation of a
C¹ function with its integrated gradient norm (§5.1, unnumbered example, pp. 197–198).
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

/-- Every BV function on an open set is a strict limit of BV functions smooth on that set:
L¹ convergence together with convergence of the variations. -/
theorem smooth_strict_approximation {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : MemBV Ω u) :
    ∃ v : ℕ → E d → ℝ,
      (∀ n, MemBV Ω (v n) ∧ ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (v n) Ω) ∧
      Tendsto (fun n => eLpNorm (v n - u) 1 (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => variation Ω (v n)) atTop (𝓝 (variation Ω u)) := by
  sorry

/-- The variation of a C¹ function on an open set is its integrated gradient norm. -/
theorem variation_eq_lintegral_fderiv {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
    variation Ω u = ∫⁻ x in Ω, ENNReal.ofReal ‖fderiv ℝ u x‖ := by
  sorry

end AnalysisBase.BoundedVariation
