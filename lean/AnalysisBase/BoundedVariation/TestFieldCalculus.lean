/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-! # Calculus of the divergence of a test field

Two general facts about `div ψ` for a vector field `ψ : E d → E d`, shared by the bounded
variation files: the divergence of a `C¹` field is continuous, and the divergence vanishes
outside the topological support of the field (the field is locally zero there, so the
statement needs no regularity).
-/

set_option autoImplicit false

namespace AnalysisBase.BoundedVariation

/-- The divergence of a `C¹` vector field is continuous. -/
theorem continuous_div_of_contDiff {d : ℕ} {ψ : E d → E d} (hψ : ContDiff ℝ 1 ψ) :
    Continuous (div ψ) :=
  continuous_finsetSum _ fun i _ =>
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hψ).continuous_fderiv (by simp)).clm_apply
      continuous_const

/-- The divergence of any vector field vanishes outside the topological support of the field. -/
theorem div_eq_zero_of_notMem_tsupport_field {d : ℕ} {ψ : E d → E d}
    {x : E d} (hx : x ∉ tsupport ψ) : div ψ x = 0 := by
  have houtside (i : Fin d) : x ∉ tsupport (fun y => ψ y i) := fun h =>
    hx ((tsupport_comp_subset (g := fun y : E d => y i) rfl ψ) h)
  simp [div, coordDeriv, fderiv_of_notMem_tsupport ℝ (houtside _)]

end AnalysisBase.BoundedVariation
