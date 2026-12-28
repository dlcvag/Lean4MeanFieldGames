/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalDefs
import Papers.GomesUcer2026.StrongDefs
import AnalysisBase.BoundedVariation.CylinderBVStableCongr

/-!
# The classes `𝒰(m)` and `𝒮(m)` as classes of functions modulo null sets

`exists_max_element` works with sets of functions `Q d → ℝ` and produces the maximal element as
an almost-everywhere limit, so it is only defined up to null sets. The classes are sets of
functions; this file shows that membership depends only on the almost-everywhere class, which is
what the instantiation of `exists_max_element` (closure of `𝒰(m)` under `w =ᵐ w'`) needs.

* `valueClass_congr_ae`: `u ∈ 𝒰(m)`, `u =ᵐ u'` imply `u' ∈ 𝒰(m)`.
* `subsolutionClass_congr_ae`: the same for `𝒮(m)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Congr

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ}

theorem valueClass_congr_ae {u u' : Q d → ℝ} (hu : u ∈ ValueClassCyl D m)
    (he : u =ᵐ[cylinderMeasure d T] u') : u' ∈ ValueClassCyl D m := by
  obtain ⟨gr, τ, a, bT, hsol, h4, h5⟩ := hu
  exact ⟨gr, τ, a, bT, { hsol with
    value_bv := hsol.value_bv.congr_ae he
    traces := hsol.traces.congr_ae he }, h4, h5⟩

theorem subsolutionClass_congr_ae {u u' : Q d → ℝ} (hu : u ∈ SubsolutionClassCyl D m)
    (he : u =ᵐ[cylinderMeasure d T] u') : u' ∈ SubsolutionClassCyl D m := by
  obtain ⟨gr, τ, a, bT, hBV, htr, h4, h5, hsing, hj, hterm⟩ := hu
  exact ⟨gr, τ, a, bT, hBV.congr_ae he, htr.congr_ae he, h4, h5, hsing, hj, hterm⟩

end Congr

end

end Papers.GomesUcer2026
