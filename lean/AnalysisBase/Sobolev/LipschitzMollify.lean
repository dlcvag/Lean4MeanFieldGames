/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Mollification

/-!
# Mollification of Lipschitz functions: bounded, almost everywhere convergent gradients

On a finite-dimensional real normed space `E` with an additive Haar measure `μ`, let `g : E → ℝ`
be `L`-Lipschitz and let `ρ_k` be normed bump functions with outer radii `r_k → 0`. The
convolutions `G_k = g ⋆ ρ_k` are `C¹` (in fact smooth) and

* `|G_k x - g x| ≤ L r_k` for all `x` (uniform convergence);
* `|fderiv G_k x v| ≤ L ‖v‖` for all `x`, `v` (the gradients are bounded by the Lipschitz constant);
* for each `v`, `fderiv G_k x v → fderiv g x v` for `μ`-almost every `x` (Rademacher's theorem
  gives the a.e. gradient, and the Lebesgue differentiation theorem the convergence).

The key identity is that the derivative commutes with the convolution:
`fderiv (g ⋆ ρ) z v = ((lineDeriv g · v) ⋆ ρ) z`, by the integration by parts of Mathlib for
Lipschitz functions (`LipschitzWith.integral_lineDeriv_mul_eq`).

## Main results

* `AnalysisBase.Sobolev.fderiv_mollify_apply`: the commutation formula.
* `AnalysisBase.Sobolev.exists_lipschitz_mollifiers`: the sequence `G_k` with the three properties
  above.
-/

open MeasureTheory Filter Topology Set Metric Function ContinuousLinearMap
open scoped Convolution NNReal

namespace AnalysisBase.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **The derivative of a mollified Lipschitz function.** For `g` Lipschitz and `ρ` of class `C¹`
with compact support, the directional derivative of `g ⋆ ρ` is the convolution of `ρ` with the
(almost everywhere defined) directional derivative of `g`. -/
theorem fderiv_mollify_apply {g : E → ℝ} {C : ℝ≥0} (hg : LipschitzWith C g)
    {ρ : E → ℝ} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ) (z v : E) :
    fderiv ℝ (g ⋆[lsmul ℝ ℝ, μ] ρ) z v = ∫ t, lineDeriv ℝ g t v * ρ (z - t) ∂μ := by
  have hf : LocallyIntegrable g μ := hg.continuous.locallyIntegrable
  have h1 := hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf hρ z
  rw [h1.fderiv]
  have hint : Integrable (fun t => ((lsmul ℝ ℝ).precompR E) (g t) (fderiv ℝ ρ (z - t))) μ := by
    have := ((hc.fderiv ℝ).convolutionExists_right ((lsmul ℝ ℝ).precompR E) hf
      (hρ.continuous_fderiv one_ne_zero) z)
    exact this.integrable
  have h2 : ((g ⋆[(lsmul ℝ ℝ).precompR E, μ] fderiv ℝ ρ) z) v =
      ∫ t, fderiv ℝ ρ (z - t) v * g t ∂μ := by
    change (∫ t, ((lsmul ℝ ℝ).precompR E) (g t) (fderiv ℝ ρ (z - t)) ∂μ) v = _
    rw [ContinuousLinearMap.integral_apply hint]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp [mul_comm]
  rw [h2]
  set φ : E → ℝ := fun t => ρ (z - t) with hφ
  have hφd : ContDiff ℝ 1 φ := hρ.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.subLeft z)
  obtain ⟨D, hD⟩ := hφd.lipschitzWith_of_hasCompactSupport hφc one_ne_zero
  have hibp := hg.integral_lineDeriv_mul_eq (μ := μ) hD hφc v
  have hl : ∀ t, lineDeriv ℝ φ t (-v) = fderiv ℝ ρ (z - t) v := by
    intro t
    have hd : HasFDerivAt φ ((fderiv ℝ ρ (z - t)).comp (-(ContinuousLinearMap.id ℝ E))) t :=
      ((hρ.differentiable one_ne_zero (z - t)).hasFDerivAt).comp t
        ((hasFDerivAt_id t).const_sub z)
    rw [hd.differentiableAt.lineDeriv_eq_fderiv, hd.fderiv]
    simp
  simp only [hl] at hibp
  exact hibp.symm

/-- Convolution of real functions is commutative (with the scalar product as pairing): the
Sobolev name of `AnalysisBase.Lp.convolution_lsmul_comm`. -/
theorem convolution_lsmul_comm (f g : E → ℝ) (z : E) :
    (f ⋆[lsmul ℝ ℝ, μ] g) z = (g ⋆[lsmul ℝ ℝ, μ] f) z :=
  AnalysisBase.Lp.convolution_lsmul_comm μ f g z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A Lipschitz function has line derivatives bounded by `C ‖v‖` everywhere. -/
theorem abs_lineDeriv_le {g : E → ℝ} {C : ℝ≥0} (hg : LipschitzWith C g) (x v : E) :
    |lineDeriv ℝ g x v| ≤ C * ‖v‖ := by
  have := norm_lineDeriv_le_of_lip' (𝕜 := ℝ) (v := v) (f := g) (x₀ := x) (C := C)
    C.coe_nonneg (Eventually.of_forall fun y => by
      rw [← dist_eq_norm, ← dist_eq_norm]; exact hg.dist_le_mul y x)
  simpa using this

/-- **Bounded, almost everywhere convergent mollifications of a Lipschitz function.** -/
theorem exists_lipschitz_mollifiers {g : E → ℝ} {C : ℝ≥0} (hg : LipschitzWith C g)
    (r : ℕ → ℝ) (hr : ∀ k, 0 < r k) (hr0 : Tendsto r atTop (𝓝 0)) :
    ∃ G : ℕ → E → ℝ, (∀ k, ContDiff ℝ 1 (G k)) ∧ (∀ k x, |G k x - g x| ≤ C * r k) ∧
      (∀ k x v, |fderiv ℝ (G k) x v| ≤ C * ‖v‖) ∧
      ∀ v, ∀ᵐ x ∂μ, Tendsto (fun k => fderiv ℝ (G k) x v) atTop (𝓝 (fderiv ℝ g x v)) := by
  let φ : ℕ → ContDiffBump (0 : E) := fun k =>
    ⟨r k / 2, r k, half_pos (hr k), half_lt_self (hr k)⟩
  have hφout : ∀ k, (φ k).rOut = r k := fun k => rfl
  have hφin : ∀ k, (φ k).rIn = r k / 2 := fun k => rfl
  have hloc : LocallyIntegrable g μ := hg.continuous.locallyIntegrable
  refine ⟨fun k => g ⋆[lsmul ℝ ℝ, μ] ((φ k).normed μ), ?_, ?_, ?_, ?_⟩
  · intro k
    exact (φ k).hasCompactSupport_normed.contDiff_convolution_right _ hloc
      (φ k).contDiff_normed
  · intro k x
    change |(g ⋆[lsmul ℝ ℝ, μ] ((φ k).normed μ)) x - g x| ≤ C * r k
    rw [convolution_lsmul_comm]
    have := (φ k).dist_normed_convolution_le (μ := μ) (g := g)
      hg.continuous.aestronglyMeasurable (x₀ := x) (ε := C * r k) (fun y hy => by
        have h1 := hg.dist_le_mul y x
        have h2 : dist y x < r k := hy
        have : (C : ℝ) * dist y x ≤ C * r k :=
          mul_le_mul_of_nonneg_left h2.le C.coe_nonneg
        exact h1.trans this)
    simpa [Real.dist_eq] using this
  · intro k x v
    rw [fderiv_mollify_apply μ hg (φ k).contDiff_normed (φ k).hasCompactSupport_normed]
    have hρc : Continuous (fun t => (φ k).normed μ (x - t)) :=
      ((φ k).contDiff_normed (n := 1)).continuous.comp (continuous_const.sub continuous_id)
    have hρi : Integrable (fun t => (φ k).normed μ (x - t)) μ :=
      hρc.integrable_of_hasCompactSupport
        ((φ k).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x))
    have hρ1 : ∫ t, (φ k).normed μ (x - t) ∂μ = 1 := by
      rw [integral_sub_left_eq_self (fun t => (φ k).normed μ t) μ x]
      exact (φ k).integral_normed
    rw [← Real.norm_eq_abs]
    calc ‖∫ t, lineDeriv ℝ g t v * (φ k).normed μ (x - t) ∂μ‖
        ≤ ∫ t, (C * ‖v‖) * (φ k).normed μ (x - t) ∂μ := by
          refine norm_integral_le_of_norm_le (hρi.const_mul _)
            (Eventually.of_forall fun t => ?_)
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ((φ k).nonneg_normed _)]
          exact mul_le_mul_of_nonneg_right (abs_lineDeriv_le hg t v) ((φ k).nonneg_normed _)
      _ = C * ‖v‖ := by rw [integral_const_mul, hρ1, mul_one]
  · intro v
    have hlocv : LocallyIntegrable (fun x => lineDeriv ℝ g x v) μ :=
      hg.locallyIntegrable_lineDeriv v
    have hleb := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := μ)
      (φ := φ) (l := atTop) (K := 2) (by simpa [hφout] using hr0)
      (Eventually.of_forall fun k => by rw [hφout, hφin]; linarith [hr k]) hlocv
    filter_upwards [hleb, hg.ae_differentiableAt (μ := μ)] with x hx hdx
    have hform : ∀ k, fderiv ℝ (g ⋆[lsmul ℝ ℝ, μ] ((φ k).normed μ)) x v =
        ((φ k).normed μ ⋆[lsmul ℝ ℝ, μ] (fun y => lineDeriv ℝ g y v)) x := by
      intro k
      rw [fderiv_mollify_apply μ hg (φ k).contDiff_normed (φ k).hasCompactSupport_normed,
        ← convolution_lsmul_comm]
      rfl
    simp only [hform]
    rw [← hdx.lineDeriv_eq_fderiv]
    exact hx

end AnalysisBase.Sobolev
