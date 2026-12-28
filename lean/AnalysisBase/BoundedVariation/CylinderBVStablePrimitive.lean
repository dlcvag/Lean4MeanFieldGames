/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.Cylinder

/-!
# The time primitive of a periodic `C¹` test

For a periodic `C¹` test `φ` on `ℝ × ℝᵈ` the function `Ψ(t,x) = ∫₀ᵗ φ(s,x) ds` is again a periodic
`C¹` test, with `Ψ_t = φ` and `Ψ(0,·) = 0`. It is written, to make the dependence on the
parameter `(t,x)` regular, as `Ψ(t,x) = t ∫₀¹ φ(st, x) ds`.

* `primFun φ`, `primTest φ`: the primitive, as a function and as a `C1PeriodicTest`.
* `primTest_toCylinder_zero`: `Ψ(0,·) = 0`; `primTest_timeDeriv`: `Ψ_t = φ`.
* `primFun_eq`: `Ψ(t,x) = ∫₀ᵗ φ(s,x) ds`.

New definitions: `primFun`, `dilate`, `primDeriv`, `primTest` (for the owner's approval). No global
instance.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped Topology
open AnalysisBase.Sobolev.Cylinder AnalysisBase.Domains

namespace AnalysisBase.BoundedVariation

noncomputable section

section Primitive

variable {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The time primitive `Ψ(t,x) = t ∫₀¹ φ(s t, x) ds` of a test, as a function. -/
def primFun (φ : C1PeriodicTest d) (p : ℝ × 𝔼) : ℝ :=
  p.1 * ∫ s in (0 : ℝ)..1, φ (s * p.1, p.2)

/-- The dilation `(t,x) ↦ (s t, x)` as a continuous linear map. -/
def dilate (d : ℕ) (s : ℝ) : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) :=
  s • ((ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)))) +
    (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))

theorem dilate_apply (s : ℝ) (p : ℝ × 𝔼) : dilate d s p = (s * p.1, p.2) := by
  simp [dilate]

/-- The derivative in `(t,x)` of the integrand `t φ(s t, x)` at the parameter `s`. -/
def primDeriv (φ : C1PeriodicTest d) (p : ℝ × 𝔼) (s : ℝ) : (ℝ × 𝔼) →L[ℝ] ℝ :=
  p.1 • ((fderiv ℝ φ (dilate d s p)).comp (dilate d s)) +
    φ (dilate d s p) • ContinuousLinearMap.fst ℝ ℝ 𝔼

variable (φ : C1PeriodicTest d)

theorem continuous_dilate_apply :
    Continuous (fun q : (ℝ × 𝔼) × ℝ => dilate d q.2 q.1) := by
  have : (fun q : (ℝ × 𝔼) × ℝ => dilate d q.2 q.1) = fun q => (q.2 * q.1.1, q.1.2) := by
    funext q; exact dilate_apply q.2 q.1
  rw [this]
  exact (continuous_snd.mul (continuous_fst.fst)).prodMk (continuous_fst.snd)

theorem continuous_dilate : Continuous (fun s : ℝ => dilate d s) := by
  unfold dilate
  exact (continuous_id.smul continuous_const).add continuous_const

theorem continuous_primDeriv : Continuous (fun q : (ℝ × 𝔼) × ℝ => primDeriv φ q.1 q.2) := by
  have hf : Continuous (fderiv ℝ φ) := φ.contDiff.continuous_fderiv (by simp)
  have hφ : Continuous φ := φ.contDiff.continuous
  have hD := continuous_dilate_apply (d := d)
  have hC : Continuous (fun q : (ℝ × 𝔼) × ℝ => dilate d q.2) :=
    (continuous_dilate (d := d)).comp continuous_snd
  have h1 : Continuous (fun q : (ℝ × 𝔼) × ℝ =>
      (fderiv ℝ φ (dilate d q.2 q.1)).comp (dilate d q.2)) := (hf.comp hD).clm_comp hC
  have h2 : Continuous (fun q : (ℝ × 𝔼) × ℝ => q.1.1) := continuous_fst.fst
  exact (h2.smul h1).add ((hφ.comp hD).smul continuous_const)

theorem primIntegrand_hasFDerivAt (s : ℝ) (p : ℝ × 𝔼) :
    HasFDerivAt (fun p : ℝ × 𝔼 => p.1 * φ (dilate d s p)) (primDeriv φ p s) p := by
  have hφ : HasFDerivAt φ (fderiv ℝ φ (dilate d s p)) (dilate d s p) :=
    (φ.contDiff.differentiable (by simp) _).hasFDerivAt
  have h1 := hφ.comp p (dilate d s).hasFDerivAt
  have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := 𝔼) (p := p)).mul h1
  exact h2

/-- The integral form of the primitive. -/
theorem primFun_eq_integral (p : ℝ × 𝔼) :
    primFun φ p = ∫ s, p.1 * φ (dilate d s p) ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
  unfold primFun
  rw [integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
  simp [dilate_apply]

/-- The primitive is differentiable, with derivative the integral of `primDeriv`, and the
derivative is continuous. -/
theorem primFun_hasFDerivAt (p₀ : ℝ × 𝔼) :
    HasFDerivAt (primFun φ) (∫ s, primDeriv φ p₀ s ∂(volume.restrict (Ioc (0 : ℝ) 1))) p₀ ∧
      ContinuousAt (fun p => ∫ s, primDeriv φ p s ∂(volume.restrict (Ioc (0 : ℝ) 1))) p₀ := by
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hμ
  have hcont := continuous_primDeriv φ
  have hφ : Continuous φ := φ.contDiff.continuous
  -- a bound on the compact set `closedBall p₀ 1 × [0,1]`
  obtain ⟨C, hC⟩ := ((isCompact_closedBall p₀ 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    ).exists_bound_of_continuousOn (f := fun q : (ℝ × 𝔼) × ℝ => primDeriv φ q.1 q.2)
    hcont.continuousOn
  have hF_meas : ∀ p : ℝ × 𝔼, AEStronglyMeasurable (fun s => p.1 * φ (dilate d s p)) μ := fun p =>
    (continuous_const.mul (hφ.comp (continuous_dilate.clm_apply continuous_const))
      ).aestronglyMeasurable
  have hF'_meas : ∀ p : ℝ × 𝔼, AEStronglyMeasurable (fun s => primDeriv φ p s) μ := fun p =>
    (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hF_int : Integrable (fun s => p₀.1 * φ (dilate d s p₀)) μ := by
    refine Continuous.integrableOn_Ioc ?_
    exact continuous_const.mul (hφ.comp (continuous_dilate.clm_apply continuous_const))
  have hbound : ∀ᵐ s ∂μ, ∀ p ∈ Metric.closedBall p₀ 1, ‖primDeriv φ p s‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs p hp
    exact hC (p, s) ⟨hp, ⟨hs.1.le, hs.2⟩⟩
  have hdiff : ∀ᵐ s ∂μ, ∀ p ∈ Metric.closedBall p₀ 1,
      HasFDerivAt (fun p : ℝ × 𝔼 => p.1 * φ (dilate d s p)) (primDeriv φ p s) p :=
    Eventually.of_forall fun s p _ => primIntegrand_hasFDerivAt φ s p
  refine ⟨?_, ?_⟩
  · have := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
      (F := fun p s => p.1 * φ (dilate d s p)) (F' := fun p s => primDeriv φ p s)
      (Metric.closedBall_mem_nhds p₀ zero_lt_one) (Eventually.of_forall hF_meas) hF_int
      (hF'_meas p₀) hbound (integrable_const C) hdiff
    refine (this.congr_of_eventuallyEq ?_)
    exact Eventually.of_forall fun p => primFun_eq_integral φ p
  · refine continuousAt_of_dominated (bound := fun _ => C) (Eventually.of_forall hF'_meas)
      ?_ (integrable_const C) ?_
    · exact eventually_iff_exists_mem.mpr ⟨Metric.closedBall p₀ 1,
        Metric.closedBall_mem_nhds p₀ zero_lt_one, fun p hp => hbound.mono fun s hs => hs p hp⟩
    · exact Eventually.of_forall fun s =>
        (hcont.comp (continuous_id.prodMk continuous_const)).continuousAt

theorem contDiff_primFun : ContDiff ℝ 1 (primFun φ) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p₀ => (primFun_hasFDerivAt φ p₀).1.differentiableAt, ?_⟩
  rw [continuous_iff_continuousAt]
  intro p₀
  have : fderiv ℝ (primFun φ) =
      fun p => ∫ s, primDeriv φ p s ∂(volume.restrict (Ioc (0 : ℝ) 1)) :=
    funext fun p => (primFun_hasFDerivAt φ p).1.fderiv
  rw [this]
  exact (primFun_hasFDerivAt φ p₀).2

theorem clm_apply_scal (L : (ℝ × 𝔼) →L[ℝ] ℝ) (a : ℝ) : L (a, 0) = a * L (1, 0) := by
  have : ((a, (0 : 𝔼)) : ℝ × 𝔼) = a • ((1 : ℝ), (0 : 𝔼)) := by ext <;> simp
  rw [this, map_smul, smul_eq_mul]

/-- `∂ₜΨ = φ`. -/
theorem primFun_fderiv_time (p : ℝ × 𝔼) : fderiv ℝ (primFun φ) p (1, 0) = φ p := by
  rw [(primFun_hasFDerivAt φ p).1.fderiv]
  have hcp : Continuous (fun s : ℝ => primDeriv φ p s) :=
    (continuous_primDeriv φ).comp ((continuous_const (y := p)).prodMk continuous_id)
  have hcp' : Continuous (fun s : ℝ => primDeriv φ p s ((1 : ℝ), (0 : 𝔼))) :=
    hcp.clm_apply continuous_const
  have hint : IntegrableOn (fun s : ℝ => primDeriv φ p s) (Ioc (0 : ℝ) 1) volume :=
    hcp.integrableOn_Ioc
  have h1 : (∫ s, primDeriv φ p s ∂(volume.restrict (Ioc (0 : ℝ) 1))) ((1 : ℝ), (0 : 𝔼)) =
      ∫ s in (0 : ℝ)..1, primDeriv φ p s ((1 : ℝ), (0 : 𝔼)) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : 𝔼))).integral_comp_comm hint).symm
  rw [h1]
  have hder : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s * φ (s * p.1, p.2))
      (primDeriv φ p s ((1 : ℝ), (0 : 𝔼))) s := by
    intro s _
    have hl : HasDerivAt (fun s : ℝ => ((s * p.1, p.2) : ℝ × 𝔼)) (p.1, 0) s := by
      have := ((hasDerivAt_id s).mul_const p.1).prodMk (hasDerivAt_const s p.2)
      simpa using this
    have h2 := (φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hl
    have h3 := (hasDerivAt_id s).mul h2
    refine h3.congr_deriv ?_
    have e1 := clm_apply_scal (fderiv ℝ φ (s * p.1, p.2)) p.1
    have e2 := clm_apply_scal (fderiv ℝ φ (s * p.1, p.2)) s
    simp only [primDeriv, dilate_apply, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      ContinuousLinearMap.coe_fst', mul_one, id]
    rw [e1, e2]
    simp only [Function.comp_apply, id]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcp'.intervalIntegrable _ _)]
  simp

/-- Periodic in space. -/
theorem primFun_periodic (t : ℝ) :
    IsPeriodic (fun x : 𝔼 => primFun φ (t, x)) := by
  intro k x
  have h : ∀ s : ℝ, φ (s * t, x + WithLp.toLp 2 (fun i => (k i : ℝ))) = φ (s * t, x) :=
    fun s => φ.periodic (s * t) k x
  simp only [primFun, h]

/-- The time primitive of a test, as a test. -/
def primTest : C1PeriodicTest d where
  toFun := primFun φ
  contDiff := contDiff_primFun φ
  periodic := primFun_periodic φ

theorem primTest_apply (p : ℝ × 𝔼) : primTest φ p = primFun φ p := rfl

theorem primFun_zero (x : 𝔼) : primFun φ (0, x) = 0 := by
  simp [primFun]

theorem primTest_timeDeriv (z : ℝ × UnitAddTorus (Fin d)) :
    (primTest φ).timeDeriv z = φ.toCylinder z := by
  unfold C1PeriodicTest.timeDeriv C1PeriodicTest.toCylinder
  exact primFun_fderiv_time φ _

/-- `Ψ(t,x) = ∫₀ᵗ φ(s,x) ds`. -/
theorem primFun_eq (t : ℝ) (x : 𝔼) : primFun φ (t, x) = ∫ s in (0 : ℝ)..t, φ (s, x) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [primFun]
  · have h1 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (fun s => φ (s, x)) ht
    have h2 : (∫ s in (0 : ℝ)..1, φ (s * t, x)) = ∫ s in (0 : ℝ)..1, φ (t * s, x) := by
      congr 1; funext s; rw [mul_comm]
    show t * (∫ s in (0 : ℝ)..1, φ (s * t, x)) = _
    rw [h2, h1]
    simp [smul_eq_mul, ht]

end Primitive

end

end AnalysisBase.BoundedVariation
