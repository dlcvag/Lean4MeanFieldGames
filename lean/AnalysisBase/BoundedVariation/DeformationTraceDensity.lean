/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationBasic
import AnalysisBase.Sobolev.LipschitzTraceInequality

/-! # Smooth fields are dense in `L¹` of the boundary

On a bounded open set with Lipschitz boundary the surface measure is finite, so a continuous field
with compact support approximates an integrable field in `L¹(∂Ω)`, and a smooth field with compact
support approximates the continuous one uniformly, by mollification. This is the density used
for Gagliardo's construction in the surjectivity of the trace (Temam and Strang, *Functions of
bounded deformation* (1980), p. 12).

* `exists_smooth_field_approx`: uniform approximation of a continuous field by a smooth one.
* `exists_smooth_field_close`: `L¹(∂Ω)` approximation of an integrable field. -/

set_option autoImplicit false

open MeasureTheory Set Filter Metric AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff Convolution

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- **Mollification of a field.** A continuous field with compact support is a uniform limit of
smooth fields with compact support. -/
theorem exists_smooth_field_approx {g : E d → E d} (hg : Continuous g) (hc : HasCompactSupport g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : E d → E d, ContDiff ℝ 1 h ∧ HasCompactSupport h ∧ ∀ x, ‖h x - g x‖ ≤ ε := by
  have hunif : UniformContinuous g :=
    hg.uniformContinuous_of_tendsto_cocompact hc.is_zero_at_infty
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
  let φ : ContDiffBump (0 : E d) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hsm : ContDiff ℝ ∞
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g : E d → E d) :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hg.locallyIntegrable
  refine ⟨(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g : E d → E d),
    hsm.of_le (by simp), φ.hasCompactSupport_normed.convolution _ hc, fun x => ?_⟩
  have h := φ.dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := ε) hg.aestronglyMeasurable
    (fun y hy => ?_)
  · rw [← dist_eq_norm]
    exact h
  · have : dist y x < δ := mem_ball.mp hy
    exact (hgδ this).le

section Boundary

variable {n : ℕ} {Ω : Set (E (n + 1))}

/-- **Smooth fields are dense in `L¹(∂Ω)`.** -/
theorem exists_smooth_field_close (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) {g : E (n + 1) → E (n + 1)}
    (hg : Integrable g (Sobolev.boundaryMeasure Ω)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : E (n + 1) → E (n + 1), ContDiff ℝ 1 h ∧ HasCompactSupport h ∧
      ∫⁻ x, ENNReal.ofReal ‖g x - h x‖ ∂Sobolev.boundaryMeasure Ω ≤ ENNReal.ofReal δ := by
  have : IsFiniteMeasure (Sobolev.boundaryMeasure Ω) :=
    Sobolev.isFiniteMeasure_boundaryMeasure hΩ hb hL
  obtain ⟨g₁, hg₁c, hg₁, hg₁cont, -⟩ :=
    (memLp_one_iff_integrable.2 hg).exists_hasCompactSupport_eLpNorm_sub_le
      ENNReal.one_ne_top (ε := ENNReal.ofReal (δ / 2)) (by simp [hδ])
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (Sobolev.boundaryMeasure Ω univ).toReal := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ ENNReal.toReal_nonneg
  have hε' : 0 < δ / (2 * (V + 1)) := by positivity
  obtain ⟨h, h1, hc, hh⟩ := exists_smooth_field_approx hg₁cont hg₁c hε'
  refine ⟨h, h1, hc, ?_⟩
  have hsm : AEStronglyMeasurable (g - g₁) (Sobolev.boundaryMeasure Ω) :=
    hg.aestronglyMeasurable.sub hg₁cont.aestronglyMeasurable
  calc ∫⁻ x, ENNReal.ofReal ‖g x - h x‖ ∂Sobolev.boundaryMeasure Ω
      ≤ ∫⁻ x, (‖(g - g₁) x‖ₑ + ENNReal.ofReal (δ / (2 * (V + 1))))
          ∂Sobolev.boundaryMeasure Ω := by
        refine lintegral_mono fun x => ?_
        have h2 : ‖g x - h x‖ ≤ ‖(g - g₁) x‖ + δ / (2 * (V + 1)) := by
          calc ‖g x - h x‖ = ‖(g x - g₁ x) + (g₁ x - h x)‖ := by congr 1; abel
            _ ≤ ‖g x - g₁ x‖ + ‖g₁ x - h x‖ := norm_add_le _ _
            _ ≤ _ := by
              rw [norm_sub_rev (g₁ x)]
              exact add_le_add le_rfl (hh x)
        calc ENNReal.ofReal ‖g x - h x‖
            ≤ ENNReal.ofReal (‖(g - g₁) x‖ + δ / (2 * (V + 1))) := ENNReal.ofReal_le_ofReal h2
          _ ≤ _ := by
            refine ENNReal.ofReal_add_le.trans (le_of_eq ?_)
            rw [ofReal_norm]
    _ = eLpNorm (g - g₁) 1 (Sobolev.boundaryMeasure Ω) +
        ENNReal.ofReal (δ / (2 * (V + 1))) * Sobolev.boundaryMeasure Ω univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const,
          eLpNorm_one_eq_lintegral_enorm hsm]
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
        refine add_le_add hg₁ ?_
        rw [← ENNReal.ofReal_toReal (measure_ne_top (Sobolev.boundaryMeasure Ω) univ), ← hV,
          ← ENNReal.ofReal_mul hε'.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end Boundary

end

end AnalysisBase.BoundedVariation
