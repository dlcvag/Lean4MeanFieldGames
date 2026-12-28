/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Time translations of `C¹` functions on a space-time cylinder

For `u : ℝ × E → ℝ` of class `C¹`, the `L¹(Ω)`-modulus of continuity in time is controlled by the
`L¹` norm of the time derivative `∂ₜ u = fderiv ℝ u · (1, 0)` over the cylinder `(0,T) × Ω`:

* `enorm_sub_time_le`: the pointwise fundamental theorem of calculus
  `‖u(t + h, x) - u(t, x)‖ₑ ≤ |h| ∫₀¹ ‖∂ₜ u(t + s h, x)‖ₑ ds`.
* `lintegral_time_translate_le`: for `t` and `t + h` both in `(0,T)`,
  `∫ ∫_Ω ‖u(t + h, x) - u(t, x)‖ dx dt ≤ |h| ‖∂ₜ u‖_{L¹((0,T) × Ω)}`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace AnalysisBase.TimeSpaces

noncomputable section

section Time

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure E} [SFinite μ]

/-- **The fundamental theorem of calculus in time, pointwise.** -/
theorem enorm_sub_time_le {u : ℝ × E → ℝ} (hu : ContDiff ℝ 1 u) (t h : ℝ) (x : E) :
    ‖u (t + h, x) - u (t, x)‖ₑ ≤ ENNReal.ofReal |h| *
      ∫⁻ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (t + s * h, x) ((1 : ℝ), (0 : E))‖ₑ := by
  have hc : Continuous fun s : ℝ => ((t + s * h, x) : ℝ × E) := by fun_prop
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => u (t + s * h, x))
      (fderiv ℝ u (t + s * h, x) (h, 0)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => ((t + s * h, x) : ℝ × E)) ((h, (0 : E)) : ℝ × E) s := by
      have := (((hasDerivAt_id s).mul_const h).const_add t).prodMk (hasDerivAt_const s x)
      simpa using this
    have h2 : HasFDerivAt u (fderiv ℝ u (t + s * h, x)) (t + s * h, x) :=
      ((hu.differentiable (by simp)) _).hasFDerivAt
    exact h2.comp_hasDerivAt s h1
  have hcont : Continuous fun s : ℝ => fderiv ℝ u (t + s * h, x) (h, 0) :=
    ((hu.continuous_fderiv (by simp)).comp hc).clm_apply continuous_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hcont.intervalIntegrable 0 1)
  have e1 : u (t + h, x) - u (t, x) =
      ∫ s in (0 : ℝ)..1, fderiv ℝ u (t + s * h, x) (h, 0) := by
    rw [hFTC]; simp
  rw [e1, intervalIntegral.integral_of_le zero_le_one]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have e2 : ∀ s : ℝ, ‖fderiv ℝ u (t + s * h, x) (h, 0)‖ₑ =
      ENNReal.ofReal |h| * ‖fderiv ℝ u (t + s * h, x) (1, 0)‖ₑ := by
    intro s
    have : ((h, (0 : E)) : ℝ × E) = h • ((1 : ℝ), (0 : E)) := by simp
    rw [this, map_smul, smul_eq_mul, enorm_mul, Real.enorm_eq_ofReal_abs]
  simp_rw [e2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- **Time translation estimate.** For `u ∈ C¹(ℝ × E)`, `h ∈ ℝ`, the
`L¹((0,T) ∩ ((0,T) - h); L¹(Ω))` norm of `u(· + h) - u` is at most `|h|` times the `L¹` norm of
`∂ₜ u` on `(0,T) × Ω`. -/
theorem lintegral_time_translate_le {u : ℝ × E → ℝ} (hu : ContDiff ℝ 1 u) (T h : ℝ)
    (Ω : Set E) :
    ∫⁻ t in {t : ℝ | t ∈ Ioo 0 T ∧ t + h ∈ Ioo 0 T}, ∫⁻ x in Ω, ‖u (t + h, x) - u (t, x)‖ₑ ∂μ ≤
      ENNReal.ofReal |h| * ∫⁻ z in Ioo 0 T ×ˢ Ω, ‖fderiv ℝ u z ((1 : ℝ), (0 : E))‖ₑ
        ∂((volume : Measure ℝ).prod μ) := by
  set g : ℝ × E → ℝ≥0∞ := fun z => ‖fderiv ℝ u z ((1 : ℝ), (0 : E))‖ₑ with hg
  have hgc : Continuous fun z : ℝ × E => fderiv ℝ u z ((1 : ℝ), (0 : E)) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgm : Measurable g := hgc.enorm.measurable
  set S : Set ℝ := {t : ℝ | t ∈ Ioo 0 T ∧ t + h ∈ Ioo 0 T} with hS
  have hSm : MeasurableSet S :=
    measurableSet_Ioo.inter ((measurableSet_Ioo).preimage (measurable_id.add_const h))
  -- the integrand in the three variables
  have hmeas3 : ∀ t : ℝ, Measurable fun p : E × ℝ => g (t + p.2 * h, p.1) := fun t =>
    hgm.comp (by fun_prop)
  have hF : Measurable fun p : ℝ × ℝ => ∫⁻ x in Ω, g (p.1 + p.2 * h, x) ∂μ :=
    Measurable.lintegral_prod_right' (ν := μ.restrict Ω)
      (f := fun q : (ℝ × ℝ) × E => g (q.1.1 + q.1.2 * h, q.2)) (hgm.comp (by fun_prop))
  have hstep : ∀ t, ∫⁻ x in Ω, ‖u (t + h, x) - u (t, x)‖ₑ ∂μ ≤
      ENNReal.ofReal |h| * ∫⁻ x in Ω, (∫⁻ s in Ioc (0 : ℝ) 1, g (t + s * h, x)) ∂μ := by
    intro t
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x => enorm_sub_time_le hu t h x
  calc ∫⁻ t in S, ∫⁻ x in Ω, ‖u (t + h, x) - u (t, x)‖ₑ ∂μ
      ≤ ∫⁻ t in S, ENNReal.ofReal |h| *
          ∫⁻ x in Ω, (∫⁻ s in Ioc (0 : ℝ) 1, g (t + s * h, x)) ∂μ :=
        lintegral_mono fun t => hstep t
    _ = ENNReal.ofReal |h| *
        ∫⁻ t in S, ∫⁻ x in Ω, (∫⁻ s in Ioc (0 : ℝ) 1, g (t + s * h, x)) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal |h| *
        ∫⁻ t in S, ∫⁻ s in Ioc (0 : ℝ) 1, (∫⁻ x in Ω, g (t + s * h, x) ∂μ) := by
        congr 1
        refine lintegral_congr fun t => ?_
        exact lintegral_lintegral_swap (hmeas3 t).aemeasurable
    _ = ENNReal.ofReal |h| *
        ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ t in S, (∫⁻ x in Ω, g (t + s * h, x) ∂μ) := by
        congr 1
        refine lintegral_lintegral_swap ?_
        exact hF.aemeasurable
    _ ≤ ENNReal.ofReal |h| *
        ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ t in Ioo 0 T, (∫⁻ x in Ω, g (t, x) ∂μ) := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc fun s hs => ?_)
        set J : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in Ω, g (t, x) ∂μ with hJ
        have hsub : S ⊆ (fun t : ℝ => t + s * h) ⁻¹' Ioo 0 T := by
          rintro t ⟨⟨ht0, htT⟩, ⟨ht1, ht2⟩⟩
          simp only [mem_preimage, mem_Ioo]
          obtain ⟨hs0, hs1⟩ := hs
          constructor <;> nlinarith [mul_pos hs0 ht1, mul_nonneg (sub_nonneg.2 hs1) ht0.le,
            mul_pos hs0 (sub_pos.2 ht2), mul_nonneg (sub_nonneg.2 hs1) (sub_pos.2 htT).le]
        have hmeasJ : Measurable J := by
          have := Measurable.lintegral_prod_right' (ν := μ.restrict Ω)
            (f := fun q : ℝ × E => g q) hgm
          exact this
        calc ∫⁻ t in S, (∫⁻ x in Ω, g (t + s * h, x) ∂μ)
            = ∫⁻ t in S, J (t + s * h) := rfl
          _ ≤ ∫⁻ t in (fun t : ℝ => t + s * h) ⁻¹' Ioo 0 T, J (t + s * h) :=
              lintegral_mono_set hsub
          _ = ∫⁻ t in Ioo 0 T, J t :=
              (measurePreserving_add_right (volume : Measure ℝ)
                (s * h)).setLIntegral_comp_preimage_emb
                (MeasurableEquiv.addRight (s * h)).measurableEmbedding J (Ioo 0 T)
    _ = ENNReal.ofReal |h| * ∫⁻ z in Ioo 0 T ×ˢ Ω, g z ∂((volume : Measure ℝ).prod μ) := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
          ENNReal.ofReal_one, mul_one, ← Measure.prod_restrict, lintegral_prod _ hgm.aemeasurable]

end Time

end

end AnalysisBase.TimeSpaces
