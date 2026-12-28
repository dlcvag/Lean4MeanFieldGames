/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Differentiation under the integral over a time interval

If `F p r` is differentiable in `p` for every `r` in a compact set `K ⊆ ℝ`, and `F` and its
derivative in `p` are jointly continuous on `U × K` with `U` a neighbourhood of `x₀`, then
`p ↦ ∫ r in k, F p r` has derivative `∫ r in k, D_p F x₀ r` at `x₀`, for any measurable
`k ⊆ K` of finite measure.
-/

open Filter MeasureTheory Metric Set Topology

namespace PDEBase.Parabolic.LocalSubsolutionEstimates

/-- Differentiation under the integral sign with continuous partial derivative on a compact
parameter interval. -/
theorem hasFDerivAt_integral_of_continuousOn_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {F : E → ℝ → G} {x₀ : E} {U : Set E} (hU : U ∈ 𝓝 x₀) {K k : Set ℝ} (hK : IsCompact K)
    (hk : MeasurableSet k) (hkfin : volume k ≠ ⊤) (hkK : k ⊆ K)
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ K))
    (hdiff : ∀ r ∈ K, ∀ p ∈ U, DifferentiableWithinAt ℝ (fun q ↦ F q r) U p)
    (hF' : ContinuousOn (Function.uncurry fun q r ↦ fderiv ℝ (fun p ↦ F p r) q) (U ×ˢ K)) :
    HasFDerivAt (fun p ↦ ∫ r in k, F p r) (∫ r in k, fderiv ℝ (fun p ↦ F p r) x₀) x₀ := by
  have _ : IsFiniteMeasure (volume.restrict k) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hkfin⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  set ε' := ε / 2 with hε'
  have hε'0 : 0 < ε' := by positivity
  have hcb : closedBall x₀ ε' ⊆ U := (closedBall_subset_ball (by linarith)).trans hεU
  have hdiffAt : ∀ r ∈ K, ∀ p ∈ ball x₀ ε, HasFDerivAt (fun q ↦ F q r)
      (fderiv ℝ (fun q ↦ F q r) p) p := fun r hr p hp ↦
    ((hdiff r hr p (hεU hp)).differentiableAt (mem_nhds_iff.mpr ⟨ball x₀ ε, hεU, isOpen_ball, hp⟩)
      ).hasFDerivAt
  have hcont_r : ∀ p ∈ U, ContinuousOn (F p) K := fun p hp ↦
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun r hr ↦ mk_mem_prod hp hr
  -- a bound for the derivative on a closed ball
  obtain ⟨B, hB⟩ := ((isCompact_closedBall x₀ ε').prod hK).bddAbove_image
    ((hF'.mono (prod_mono hcb Subset.rfl)).norm)
  have hB' : ∀ p ∈ closedBall x₀ ε', ∀ r ∈ K,
      ‖fderiv ℝ (fun q ↦ F q r) p‖ ≤ B := fun p hp r hr ↦
    hB ⟨(p, r), mk_mem_prod hp hr, rfl⟩
  have hx₀U : x₀ ∈ U := mem_of_mem_nhds hU
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun p r ↦ fderiv ℝ (fun q ↦ F q r) p) (bound := fun _ ↦ B)
    (ball_mem_nhds x₀ hε'0) ?_ ?_ ?_ ?_ (integrable_const B) ?_
  · filter_upwards [hU] with p hp
    exact ((hcont_r p hp).mono hkK).aestronglyMeasurable hk
  · exact ((hcont_r x₀ hx₀U).integrableOn_compact hK).mono_set hkK
  · exact ((hF'.comp (continuousOn_const.prodMk continuousOn_id) fun r hr ↦
      mk_mem_prod hx₀U hr).mono hkK).aestronglyMeasurable hk
  · refine (ae_restrict_iff' hk).mpr (Eventually.of_forall fun r hr p hp ↦ ?_)
    exact hB' p (ball_subset_closedBall hp) r (hkK hr)
  · refine (ae_restrict_iff' hk).mpr (Eventually.of_forall fun r hr p hp ↦ ?_)
    exact hdiffAt r (hkK hr) p (ball_subset_ball (by linarith) hp)

end PDEBase.Parabolic.LocalSubsolutionEstimates
