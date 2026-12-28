/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-!
# Challenge: elementary algebraic and geometric properties of variation

Subadditivity, absolute homogeneity, linear closure of BV, domain monotonicity, and
translation and reflection invariance of the variational supremum.
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

/-- Extended-valued subadditivity and absolute homogeneity of variation for locally integrable
functions on an open Euclidean set. -/
theorem variation_seminorm {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u v : E d → ℝ} (hu : LocallyIntegrableOn u Ω volume)
    (hv : LocallyIntegrableOn v Ω volume) (c : ℝ) :
    variation Ω (u + v) ≤ variation Ω u + variation Ω v ∧
      variation Ω (c • u) = ENNReal.ofReal |c| * variation Ω u := by
  sorry

/-- Closure of BV on an open Euclidean set under addition and real scalar multiplication. -/
theorem bv_linear_space {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u v : E d → ℝ} (hu : MemBV Ω u) (hv : MemBV Ω v) (c : ℝ) :
    MemBV Ω (u + v) ∧ MemBV Ω (c • u) := by
  sorry

/-- Monotonicity of variation on nested open sets for a function integrable on the larger set. -/
theorem variation_monotone_domain {d : ℕ} {Ω' Ω : Set (E d)}
    (hΩ' : IsOpen Ω') (hΩ : IsOpen Ω) (hsub : Ω' ⊆ Ω)
    {u : E d → ℝ} (hu : IntegrableOn u Ω volume) :
    variation Ω' u ≤ variation Ω u := by
  sorry

/-- Translation and reflection invariance of the totalized variational supremum, without an
integrability assumption on the function. -/
theorem variation_translation_invariance {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (u : E d → ℝ) (h : E d) :
    variation ((fun x => x + h) ⁻¹' Ω) (fun x => u (x + h)) = variation Ω u ∧
      variation ((fun x => -x) ⁻¹' Ω) (fun x => u (-x)) = variation Ω u := by
  sorry

end AnalysisBase.BoundedVariation
