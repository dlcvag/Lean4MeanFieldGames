/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-! # Non-vacuity examples for Euclidean BV

Zero has zero variation and zero distributional gradient. Constants on bounded open sets
have zero variation, since the compactly supported tests contribute no boundary term.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

/-- The zero function has zero variation on every set. -/
theorem variation_zero {d : ℕ} (Ω : Set (E d)) : variation Ω (fun _ => 0) = 0 := by
  simp [variation]

/-- The zero function belongs to BV on every set. -/
theorem memBV_zero {d : ℕ} (Ω : Set (E d)) : MemBV Ω (fun _ => 0) := by
  simp [MemBV, variation_zero]

/-- The zero vector measure represents the weak gradient of the zero function. -/
theorem hasBVGradient_zero {d : ℕ} (Ω : Set (E d)) :
    HasBVGradient Ω (fun _ => 0) 0 := by
  simp [HasBVGradient]

private theorem integral_coordDeriv_eq_zero {d : ℕ} {f : E d → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin d) :
    ∫ x, coordDeriv f i x = 0 := by
  have hi : Integrable (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (E d))) (f := fun _ => (1 : ℝ)) (g := f)
    (v := EuclideanSpace.single i 1)
    (by simp) (by simpa using hi)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable (by simp) x)
  simpa [coordDeriv] using h

private theorem integral_div_eq_zero {d : ℕ} {Ω : Set (E d)} (φ : UnitField d Ω) :
    ∫ x in Ω, div φ.val x = 0 := by
  have hr (i : Fin d) : ContDiff ℝ 1 (fun x => φ.val x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp φ.regular
  have hc (i : Fin d) : HasCompactSupport (fun x => φ.val x i) :=
    φ.compact.comp_left (g := fun x : E d => x i) rfl
  have hi (i : Fin d) : Integrable (fun x => coordDeriv (fun y => φ.val y i) i x) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((hr i).continuous_fderiv (by simp)).clm_apply continuous_const
    · exact (hc i).fderiv_apply ℝ _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · change (∫ x, ∑ i, coordDeriv (fun y => φ.val y i) i x) = 0
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp [integral_coordDeriv_eq_zero (hr _) (hc _)]
  · intro x hx
    have houtside (i : Fin d) : x ∉ tsupport (fun y => φ.val y i) := by
      intro h
      exact hx (φ.inside ((tsupport_comp_subset (g := fun y : E d => y i) rfl φ.val) h))
    simp [div, coordDeriv, fderiv_of_notMem_tsupport ℝ (houtside _)]

/-- Constants have zero variation: interior compactly supported tests have no boundary term. -/
theorem variation_const {d : ℕ} (Ω : Set (E d)) (c : ℝ) :
    variation Ω (fun _ => c) = 0 := by
  simp [variation, integral_const_mul, integral_div_eq_zero]

/-- Every constant is BV on a bounded set, in particular on every bounded open set. -/
theorem memBV_const {d : ℕ} {Ω : Set (E d)} (hΩ : Bornology.IsBounded Ω) (c : ℝ) :
    MemBV Ω (fun _ => c) := by
  exact ⟨integrableOn_const hΩ.measure_lt_top.ne, by simp [variation_const]⟩

/-- The nonzero constant one is BV on the open unit ball. -/
theorem memBV_one_ball (d : ℕ) : MemBV (Metric.ball (0 : E d) 1) (fun _ => 1) :=
  memBV_const (Metric.isBounded_ball) 1

end AnalysisBase.BoundedVariation
