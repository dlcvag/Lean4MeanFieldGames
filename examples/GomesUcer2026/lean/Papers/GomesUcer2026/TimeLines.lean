/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.BasicEnergy

/-!
# Integration along the time lines

Step 2 of `prop:uinitial.and.m.bound` (`main.tex` 1676–1700) integrates the Hamilton–Jacobi
inequality `-u_t ≤ C (m^(β-1) + V)` in time at fixed `x`
(`pre-sesqui-estimate.for-remark-reference`)
and then raises it to the power `β′` and uses Jensen (`sesqui-estimate`). This file provides:

* `ae_ae_time`: an a.e. statement on the cylinder holds on a.e. time line;
* `slice_formula`: the trace at time `s` is `u_T(x) - ∫_s^T u_t(r,x) dr` for a.e. `x`;
* `slice_le_integral`: the one-sided bound of `pre-sesqui-estimate.for-remark-reference`;
* `time_jensen`: `(∫_0^T f)^p ≤ T^(p-1) ∫_0^T f^p`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Sobolev.CylinderGreen
open AnalysisBase.Sobolev.CylinderRepresentative

namespace Papers.GomesUcer2026

noncomputable section

/-- An a.e. statement on the cylinder holds on almost every time line. -/
theorem ae_ae_time {d : ℕ} {T : ℝ} {P : Q d → Prop}
    (h : ∀ᵐ z ∂cylinderMeasure d T, P z) :
    ∀ᵐ x ∂torusMeasure d, ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) T)), P (r, x) := by
  have hq : QuasiMeasurePreserving (Prod.swap : UnitAddTorus (Fin d) × ℝ → ℝ × _)
      ((torusMeasure d).prod (volume.restrict (Ioo (0 : ℝ) T)))
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (torusMeasure d)) :=
    (Measure.measurePreserving_swap).quasiMeasurePreserving
  have h' := hq.ae h
  exact Measure.ae_ae_of_ae_prod h'

/-- Hölder in time: `(∫_0^T f)^p ≤ T^(p-1) ∫_0^T f^p`. -/
theorem time_jensen {T p : ℝ} (hT : 0 < T) (hp : 1 < p) {f : ℝ → ℝ}
    (hf0 : ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) T)), 0 ≤ f r)
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) T)))
    (hfi : Integrable (fun r => f r ^ p) (volume.restrict (Ioo (0 : ℝ) T))) :
    (∫ r in Ioo (0 : ℝ) T, f r) ^ p ≤ T ^ (p - 1) * ∫ r in Ioo (0 : ℝ) T, f r ^ p := by
  set ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T) with hν
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp
  set q := Real.conjExponent p with hq
  have hq1 : 1 < q := hpq.symm.lt
  have hfp : MemLp f (ENNReal.ofReal p) ν := by
    have hp0 : ENNReal.ofReal p ≠ 0 := by simp; linarith
    have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have := (memLp_norm_rpow_iff (p := ENNReal.ofReal p) (q := ENNReal.ofReal p) hfm hp0 hptop).1
    refine this ?_
    rw [ENNReal.div_self hp0 hptop, memLp_one_iff_integrable]
    rw [ENNReal.toReal_ofReal (by linarith)]
    refine hfi.congr ?_
    filter_upwards [hf0] with r hr
    rw [Real.norm_of_nonneg hr]
  have hg : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal q) ν := memLp_const _
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf0
    (Eventually.of_forall fun _ => zero_le_one) hfp hg
  have hν1 : (∫ r : ℝ, (1 : ℝ) ^ q ∂ν) = T := by
    simp [hν, Real.one_rpow, Measure.real, Real.volume_Ioo, hT.le]
  simp only [mul_one, hν1] at hH
  have hI0 : 0 ≤ ∫ r, f r ∂ν := integral_nonneg_of_ae hf0
  have hJ0 : 0 ≤ ∫ r, f r ^ p ∂ν := integral_nonneg_of_ae (by
    filter_upwards [hf0] with r hr using Real.rpow_nonneg hr _)
  have h2 := Real.rpow_le_rpow hI0 hH (by linarith : (0 : ℝ) ≤ p)
  rw [Real.mul_rpow (Real.rpow_nonneg hJ0 _) (Real.rpow_nonneg hT.le _),
    ← Real.rpow_mul hJ0, ← Real.rpow_mul hT.le] at h2
  have e1 : 1 / p * p = 1 := by field_simp
  have e2 : 1 / q * p = p - 1 := by
    have : q = p / (p - 1) := rfl
    rw [this]; field_simp
  rw [e1, Real.rpow_one, e2] at h2
  rw [mul_comm]
  exact h2

section Slices

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

theorem integrable_dt (u : SobolevGraph d T g) : Integrable (dt u) (cylinderMeasure d T) :=
  (memLp_dt D u).integrable (by rw [ENNReal.one_le_ofReal]; exact D.gamma_gt_one.le)

/-- The trace at time `s` is `u_T(x) - ∫_s^T u_t(r,x) dr` for a.e. `x`. -/
theorem slice_formula {u : SobolevGraph d T g}
    (hu : ∀ᵐ x ∂torusMeasure d, terminalTrace D.hT g u x = terminalValue D x)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∀ᵐ x ∂torusMeasure d,
      sliceTrace D.hT g hs u x = terminalValue D x - ∫ r in s..T, dt u (r, x) := by
  have h := sliceTrace_sub_eq_toLp_intervalSlice D.hT hs (right_mem_Icc.mpr D.hT.le) u
  have h1 := Lp.coeFn_sub (sliceTrace D.hT g (right_mem_Icc.mpr D.hT.le) u)
    (sliceTrace D.hT g hs u)
  rw [h] at h1
  have h2 := MemLp.coeFn_toLp (memLp_intervalSlice hs (right_mem_Icc.mpr D.hT.le)
    (Lp.memLp (u.1 (some none))))
  filter_upwards [hu, h1, h2] with x hx h1x h2x
  have h3 : terminalTrace D.hT g u x = sliceTrace D.hT g (right_mem_Icc.mpr D.hT.le) u x := rfl
  rw [Pi.sub_apply] at h1x
  have h4 : ∫ r in s..T, u.1 (some none) (r, x) = ∫ r in s..T, dt u (r, x) := rfl
  linarith

/-- The one-sided bound `pre-sesqui-estimate.for-remark-reference` (`main.tex` 1688). -/
theorem slice_le_integral {u : SobolevGraph d T g}
    (hu : ∀ᵐ x ∂torusMeasure d, terminalTrace D.hT g u x = terminalValue D x)
    {F : Q d → ℝ} (hFi : Integrable F (cylinderMeasure d T))
    (hF0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ F z)
    (hdt : ∀ᵐ z ∂cylinderMeasure d T, -dt u z ≤ F z) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∀ᵐ x ∂torusMeasure d,
      sliceTrace D.hT g hs u x ≤ terminalValue D x + ∫ r in Ioo (0 : ℝ) T, F (r, x) := by
  have hgi : Integrable (dt u) ((volume.restrict (Ioo (0 : ℝ) T)).prod (torusMeasure d)) :=
    integrable_dt D u
  have hFi' : Integrable F ((volume.restrict (Ioo (0 : ℝ) T)).prod (torusMeasure d)) := hFi
  filter_upwards [slice_formula D hu hs, hgi.prod_left_ae, hFi'.prod_left_ae, ae_ae_time hdt,
    ae_ae_time hF0] with x h1 hg hF hdtx hF0x
  have hsub : Ioo s T ⊆ Ioo (0 : ℝ) T := Ioo_subset_Ioo_left hs.1
  have e1 : ∫ r in s..T, dt u (r, x) = ∫ r in Ioo s T, dt u (r, x) := by
    rw [intervalIntegral.integral_of_le hs.2, integral_Ioc_eq_integral_Ioo]
  have hg' : IntegrableOn (fun r => dt u (r, x)) (Ioo s T) := IntegrableOn.mono_set hg hsub
  have hF' : IntegrableOn (fun r => F (r, x)) (Ioo s T) := IntegrableOn.mono_set hF hsub
  have h2 : ∫ r in Ioo s T, -dt u (r, x) ≤ ∫ r in Ioo s T, F (r, x) :=
    setIntegral_mono_ae_restrict hg'.neg hF' (ae_restrict_of_ae_restrict_of_subset hsub hdtx)
  have h3 : ∫ r in Ioo s T, F (r, x) ≤ ∫ r in Ioo (0 : ℝ) T, F (r, x) :=
    setIntegral_mono_set hF hF0x (Eventually.of_forall fun x hx => hsub hx)
  rw [h1, e1]
  rw [integral_neg] at h2
  linarith

/-- `slice_s ≤ slice_t + ∫_0^T F` for `s ≤ t`, from `-u_t ≤ F` (the proof of
`prop:uepsi-lower-bound-B`, `main.tex` 1846–1851). -/
theorem slice_le_slice {u : SobolevGraph d T g}
    {F : Q d → ℝ} (hFi : Integrable F (cylinderMeasure d T))
    (hF0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ F z)
    (hdt : ∀ᵐ z ∂cylinderMeasure d T, -dt u z ≤ F z) {s t : ℝ} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    ∀ᵐ x ∂torusMeasure d,
      sliceTrace D.hT g hs u x ≤ sliceTrace D.hT g ht u x + ∫ r in Ioo (0 : ℝ) T, F (r, x) := by
  have hgi : Integrable (dt u) ((volume.restrict (Ioo (0 : ℝ) T)).prod (torusMeasure d)) :=
    integrable_dt D u
  have hFi' : Integrable F ((volume.restrict (Ioo (0 : ℝ) T)).prod (torusMeasure d)) := hFi
  have h := sliceTrace_sub_eq_toLp_intervalSlice D.hT hs ht u
  have h1 := Lp.coeFn_sub (sliceTrace D.hT g ht u) (sliceTrace D.hT g hs u)
  rw [h] at h1
  have h2 := MemLp.coeFn_toLp (memLp_intervalSlice hs ht (Lp.memLp (u.1 (some none))))
  filter_upwards [h1, h2, hgi.prod_left_ae, hFi'.prod_left_ae, ae_ae_time hdt,
    ae_ae_time hF0] with x h1x h2x hg hF hdtx hF0x
  have hsub : Ioo s t ⊆ Ioo (0 : ℝ) T := Ioo_subset_Ioo hs.1 ht.2
  have e1 : ∫ r in s..t, dt u (r, x) = ∫ r in Ioo s t, dt u (r, x) := by
    rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]
  have hg' : IntegrableOn (fun r => dt u (r, x)) (Ioo s t) := IntegrableOn.mono_set hg hsub
  have hF' : IntegrableOn (fun r => F (r, x)) (Ioo s t) := IntegrableOn.mono_set hF hsub
  have h3 : ∫ r in Ioo s t, -dt u (r, x) ≤ ∫ r in Ioo s t, F (r, x) :=
    setIntegral_mono_ae_restrict hg'.neg hF' (ae_restrict_of_ae_restrict_of_subset hsub hdtx)
  have h4 : ∫ r in Ioo s t, F (r, x) ≤ ∫ r in Ioo (0 : ℝ) T, F (r, x) :=
    setIntegral_mono_set hF hF0x (Eventually.of_forall fun x hx => hsub hx)
  rw [integral_neg] at h3
  rw [Pi.sub_apply] at h1x
  have h5 : ∫ r in s..t, u.1 (some none) (r, x) = ∫ r in s..t, dt u (r, x) := rfl
  linarith

end Slices

end

end Papers.GomesUcer2026
