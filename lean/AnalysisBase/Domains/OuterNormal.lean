/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.LipschitzGaussGreen
import AnalysisBase.Spec.Domains.OuterNormal
import AnalysisBase.Spec.Domains.LipschitzBoundary

/-!
# The outer unit normal of a bounded Lipschitz domain

A bounded open set with Lipschitz boundary has an outer unit normal for which the divergence
theorem holds (Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, §4.2 and §5.8).
It is the Borel outward normal of `exists_isOutwardNormal`, with the Gauss–Green theorem of
`integral_fderiv_eq_integral_boundaryMeasure` summed over the components of a vector field.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace AnalysisBase.Domains

open AnalysisBase.Sobolev

/-- **The divergence theorem on Lipschitz domains.** A bounded open set with Lipschitz boundary
has an outer unit normal. -/
theorem exists_isOuterUnitNormal_of_lipschitz {n : ℕ} {Ω : Set (Ambient (n + 1))}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω) :
    ∃ ν : Ambient (n + 1) → Ambient (n + 1), IsOuterUnitNormal Ω ν := by
  obtain ⟨ν, hν, hnorm⟩ := exists_isOutwardNormal (Ω := ⟨Ω, hΩ⟩) hb hL
  have hν' : IsOutwardNormal Ω ν := hν
  refine ⟨ν, hν.1, ?_, fun φ hφ _ => ?_⟩
  · exact Filter.Eventually.of_forall hnorm
  · have hc : ∀ i, ContDiff ℝ 1 (fun y => φ y i) := fun i =>
      (EuclideanSpace.proj i : Ambient (n + 1) →L[ℝ] ℝ).contDiff.comp hφ
    have key := fun i => integral_fderiv_eq_integral_boundaryMeasure
      (Ω := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (Ambient (n + 1)))) hb hL hν' (hc i) i
    simp only [TopologicalSpace.Opens.coe_mk] at key
    have e : ∀ x, ⟪φ x, ν x⟫ = ∑ i, φ x i * ν x i := fun x => by
      simp [PiLp.inner_apply, mul_comm]
    simp only [e]
    refine ⟨integrable_finsetSum _ fun i _ => (key i).2.1, ?_⟩
    unfold euclidDiv
    rw [integral_finsetSum _ fun i _ => (key i).1, integral_finsetSum _ fun i _ => (key i).2.1]
    exact Finset.sum_congr rfl fun i _ => (key i).2.2
end AnalysisBase.Domains
