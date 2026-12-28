/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The integral of a bounded measurable function against a vector measure with density

`∫ᵛ φ ∂•(μ.withDensityᵥ v) = ∫ φ • v dμ` for a finite measure `μ`, an integrable `v` with values
in Euclidean space and a bounded measurable `φ`, when the variation of `μ.withDensityᵥ v` is at
most `μ`. This is the private lemma `integral_withDensity_vector` of
`AnalysisBase.FunctionalAnalysis.VectorRiesz`, copied in order to be public; the file `VectorRiesz`
is not changed.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

/-- The Euclidean space `ℝ^d`. -/
local notation "𝔼 " d:max => EuclideanSpace ℝ (Fin d)

open Filter

set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency.types false

/-- The integral of a bounded measurable function against a vector measure with density. -/
theorem integral_withDensityᵥ_vector {α : Type*} [MeasurableSpace α] {d : ℕ}
    (μ : Measure α) [IsFiniteMeasure μ] (v : α → 𝔼 d) (hv : Integrable v μ)
    (hν : (μ.withDensityᵥ v).variation ≤ μ) (φ : α → ℝ) (hφ : Measurable φ)
    (hφb : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) :
    (∫ᵛ x, φ x ∂•(μ.withDensityᵥ v)) = ∫ x, φ x • v x ∂μ := by
  let ν := μ.withDensityᵥ v
  let : IsFiniteMeasure ν.variation := isFiniteMeasure_of_le _ hν
  have hsint (s : SimpleFunc α ℝ) : Integrable (fun x => s x • v x) μ := by
    obtain ⟨C, hC⟩ := s.exists_forall_norm_le
    exact hv.bdd_smul C s.aestronglyMeasurable (Eventually.of_forall hC)
  have hsimp (s : SimpleFunc α ℝ) :
      (∫ᵛ x, s x ∂•ν) = ∫ x, s x • v x ∂μ := by
    induction s using SimpleFunc.induction with
    | @const c A hA =>
      have hpiece : (SimpleFunc.piecewise A hA (SimpleFunc.const α c)
          (SimpleFunc.const α 0) : α → ℝ) = A.indicator (fun _ => c) := by
        ext x
        simp only [SimpleFunc.coe_piecewise, SimpleFunc.coe_const]
        rfl
      rw [hpiece, VectorMeasure.integral_indicator_const _ hA]
      change c • (μ.withDensityᵥ v) A = _
      rw [withDensityᵥ_apply hv hA]
      have hind : (fun x => A.indicator (fun _ => c) x • v x) =
          A.indicator (fun x => c • v x) := by
        ext x
        by_cases hx : x ∈ A <;> simp [hx]
      rw [hind, integral_indicator hA, integral_smul]
    | @add f g _ hf hg =>
      simp only [SimpleFunc.coe_add, Pi.add_apply, add_smul]
      rw [VectorMeasure.integral_fun_add f.integrable_of_isFiniteMeasure
        g.integrable_of_isFiniteMeasure, hf, hg, integral_add (hsint f) (hsint g)]
  obtain ⟨C, hC⟩ := hφb
  let s : ℕ → SimpleFunc α ℝ := fun n => SimpleFunc.approxOn φ hφ univ 0 (mem_univ _) n
  have hbound (n : ℕ) (x : α) : ‖s n x‖ ≤ C + C :=
    (SimpleFunc.norm_approxOn_zero_le hφ (mem_univ _) x n).trans
      (add_le_add (hC x) (hC x))
  have hlim (x : α) : Tendsto (fun n => s n x) atTop (𝓝 (φ x)) :=
    SimpleFunc.tendsto_approxOn hφ (mem_univ _) (by simp)
  have hleft : Tendsto (fun n => ∫ᵛ x, s n x ∂•ν) atTop (𝓝 (∫ᵛ x, φ x ∂•ν)) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C + C)
      (fun n => (s n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall (hbound n)) (Eventually.of_forall hlim)
  have hright : Tendsto (fun n => ∫ x, s n x • v x ∂μ) atTop
      (𝓝 (∫ x, φ x • v x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => (C + C) * ‖v x‖)
      (fun n => (s n).aestronglyMeasurable.smul hv.aestronglyMeasurable)
      (hv.norm.const_mul _) (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => (hlim x).smul_const (v x))
    change ‖s n x • v x‖ ≤ (C + C) * ‖v x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hbound n x) (norm_nonneg _)
  exact tendsto_nhds_unique hleft (by simpa only [hsimp] using hright)

end

end AnalysisBase.BoundedVariation
