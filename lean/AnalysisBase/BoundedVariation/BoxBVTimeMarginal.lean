/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVAverages

/-!
# Moments in time of a function of anisotropic bounded variation on the box cylinder

For `u` with `HasBoxBV a b T u g τ u0 uEnd uLat` and a `C¹` function `χ` of `x`, the spatial moment
`m_χ(s) = ∫_Ω u(s,x) χ(x) dx` is an integrable function of `s ∈ (0,T)`. Testing the time Green
identity with `ramp((s - t)/ε) χ(x)` and letting `ε → 0` at a Lebesgue point `t` of `m_χ` gives

* `HasBoxBV.moment_initial_ae`: `m_χ(t) = ∫ u0 χ + ∫_{s ≤ t} χ dτ` for almost every `t`;
* `HasBoxBV.moment_terminal_ae`: `m_χ(t) = ∫ uEnd χ - ∫_{s ≥ t} χ dτ` for almost every `t`.

This is the route of the periodic cylinder library with the Lebesgue differentiation theorem in
place of the one-dimensional theory of functions of bounded variation, so no hypothesis on
`BV(0,T)` is needed. The lateral boundary plays no role: `green_time` has no lateral term.

* `boxBVKernel`: the kernel `-ramp'`, a bounded continuous function supported in `[0,1]` of
  integral `1`.
* `boxBV_lebesgue_family`: Lebesgue differentiation for a family of kernels supported in balls.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric AnalysisBase.Domains
open scoped Topology ENNReal

namespace AnalysisBase.BoundedVariation

noncomputable section

/-- The smooth kernel `-ramp'`. -/
def boxBVKernel (y : ℝ) : ℝ := -deriv boxBVRamp y

theorem continuous_boxBVKernel : Continuous boxBVKernel :=
  (contDiff_boxBVRamp.continuous_deriv le_rfl).neg

theorem boxBVKernel_eq_zero {y : ℝ} (hy : y ∉ Icc (0 : ℝ) 1) : boxBVKernel y = 0 := by
  unfold boxBVKernel
  rcases not_and_or.1 hy with h | h
  · have hy0 : y < 0 := lt_of_not_ge h
    have hev : ∀ᶠ s in 𝓝 y, s < 0 := Iio_mem_nhds hy0
    have : boxBVRamp =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
      hev.mono fun s hs => boxBVRamp_eq_one (le_of_lt hs)
    rw [this.deriv_eq]; simp
  · have hy1 : 1 < y := lt_of_not_ge h
    have hev : ∀ᶠ s in 𝓝 y, 1 < s := Ioi_mem_nhds hy1
    have : boxBVRamp =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      hev.mono fun s hs => boxBVRamp_eq_zero (le_of_lt hs)
    rw [this.deriv_eq]; simp

theorem exists_bound_boxBVKernel : ∃ C : ℝ, ∀ y, |boxBVKernel y| ≤ C := by
  have hc : HasCompactSupport boxBVKernel :=
    HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun y hy =>
      boxBVKernel_eq_zero hy
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous continuous_boxBVKernel
  exact ⟨C, fun y => by simpa [Real.norm_eq_abs] using hC y⟩

theorem integral_boxBVKernel : ∫ y, boxBVKernel y = 1 := by
  have hs : ∀ y ∉ Icc (-1 : ℝ) 2, boxBVKernel y = 0 := fun y hy =>
    boxBVKernel_eq_zero fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 2)]
  have hd : ∀ x ∈ uIcc (-1 : ℝ) 2, HasDerivAt (fun y => -boxBVRamp y) (boxBVKernel x) x :=
    fun x _ => (((contDiff_boxBVRamp.differentiable one_ne_zero) x).hasDerivAt).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_boxBVKernel).intervalIntegrable _ _)]
  simp [boxBVRamp_eq_one (show (-1 : ℝ) ≤ 0 by norm_num),
    boxBVRamp_eq_zero (show (1 : ℝ) ≤ 2 by norm_num)]

theorem integral_boxBVKernel_scaled {t ε : ℝ} (hε : 0 < ε) :
    ∫ s, ε⁻¹ * boxBVKernel ((s - t) / ε) = 1 := by
  rw [integral_const_mul]
  have h1 : ∫ s, boxBVKernel ((s - t) / ε) = ∫ y, boxBVKernel (y / ε) :=
    integral_sub_right_eq_self (μ := (volume : Measure ℝ)) (fun y => boxBVKernel (y / ε)) t
  rw [h1, Measure.integral_comp_div, integral_boxBVKernel]
  simp [abs_of_pos hε, hε.ne']


/-- **Lebesgue differentiation for a family of kernels.** For almost every `t`, if kernels `K ε`
(continuous, of integral one, bounded by `C/ε`, supported in the ball of radius `ε/2` around
`w ε`) have `t` in that ball for small `ε`, then `∫ K ε f → f t`. -/
theorem boxBV_lebesgue_family {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ t : ℝ, ∀ (K : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (C : ℝ),
      (∀ ε, 0 < ε → Continuous (K ε)) →
      (∀ ε, 0 < ε → ∀ s, |K ε s| ≤ C / ε) →
      (∀ ε, 0 < ε → ∀ s, s ∉ closedBall (w ε) (ε / 2) → K ε s = 0) →
      (∀ ε, 0 < ε → ∫ s, K ε s = 1) →
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), t ∈ closedBall (w ε) (ε / 2)) →
      Tendsto (fun ε => ∫ s, K ε s * f s) (𝓝[>] 0) (𝓝 (f t)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hf 1] with t ht
  intro K w C hKc hKb hKs hK1 hmem
  have hδ : Tendsto (fun ε : ℝ => ε / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ => ε / 2) (𝓝 0) (𝓝 (0 / 2)) :=
        (continuous_id.div_const 2).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε using half_pos (show (0 : ℝ) < ε from hε)
  have hA := ht w (fun ε => ε / 2) hδ
    (hmem.mono fun ε h => by simpa using h)
  have hA' : Tendsto (fun ε => C * ⨍ y in closedBall (w ε) (ε / 2), ‖f y - f t‖) (𝓝[>] 0)
      (𝓝 0) := by simpa using hA.const_mul C
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hA'
  filter_upwards [self_mem_nhdsWithin] with ε hε'
  have hε : (0 : ℝ) < ε := hε'
  set B := closedBall (w ε) (ε / 2) with hB
  have hsupp : HasCompactSupport (K ε) :=
    HasCompactSupport.intro (isCompact_closedBall _ _) fun s hs => hKs ε hε s hs
  have hint : Integrable (fun s => K ε s * f s) volume := by
    simpa [smul_eq_mul] using hf.integrable_smul_left_of_hasCompactSupport (hKc ε hε) hsupp
  have hKi : Integrable (K ε) volume := (hKc ε hε).integrable_of_hasCompactSupport hsupp
  have e1 : (∫ s, K ε s * f s) - f t = ∫ s, K ε s * (f s - f t) := by
    simp_rw [mul_sub]
    rw [integral_sub hint (hKi.mul_const _), integral_mul_const, hK1 ε hε, one_mul]
  have e2 : ∫ s, K ε s * (f s - f t) = ∫ s in B, K ε s * (f s - f t) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
      simp [hKs ε hε s hs]).symm
  have hfB : IntegrableOn (fun s => ‖f s - f t‖) B volume :=
    ((hf.integrableOn_isCompact (isCompact_closedBall _ _)).sub
      (integrableOn_const measure_closedBall_lt_top.ne)).norm
  have hvol : volume.real B = ε := by
    rw [hB, measureReal_def, Real.volume_closedBall, ENNReal.toReal_ofReal (by linarith)]
    ring
  have e3 : ‖∫ s in B, K ε s * (f s - f t)‖ ≤ ∫ s in B, C / ε * ‖f s - f t‖ := by
    refine norm_integral_le_of_norm_le (hfB.const_mul _) (Eventually.of_forall fun s => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hKb ε hε s) (norm_nonneg _)
  rw [e1, e2]
  refine e3.trans (le_of_eq ?_)
  rw [integral_const_mul, setAverage_eq, hvol, smul_eq_mul]
  field_simp

/-! ### Moments -/

/-- **Scalar core of the initial moment identity.** If `m` is integrable on `(0,T)`, then for
almost every `t ∈ (0,T)`: whenever the forward-ramp averages `ε⁻¹ ∫_{(0,T)} k((s - t)/ε) m(s) ds`
agree for small `ε > 0` with a family `F ε` tending to `ℓ`, one has `m t = ℓ`. -/
theorem moment_initial_scalar_ae {T : ℝ} {m : ℝ → ℝ}
    (hmi : Integrable m (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t : ℝ, t ∈ Ioo 0 T → ∀ {F : ℝ → ℝ} {ℓ : ℝ}, Tendsto F (𝓝[>] 0) (𝓝 ℓ) →
      (∀ᶠ ε : ℝ in 𝓝[>] 0,
        ∫ s in Ioo 0 T, ε⁻¹ * boxBVKernel ((s - t) / ε) * m s = F ε) → m t = ℓ := by
  set f : ℝ → ℝ := (Ioo 0 T).indicator m with hf
  have hfl : LocallyIntegrable f volume :=
    ((integrable_indicator_iff measurableSet_Ioo).2 hmi).locallyIntegrable
  obtain ⟨Ck, hCk⟩ := exists_bound_boxBVKernel
  filter_upwards [boxBV_lebesgue_family hfl] with t ht htm F ℓ hF heq
  have hlim := ht (fun ε s => ε⁻¹ * boxBVKernel ((s - t) / ε)) (fun ε => t + ε / 2) Ck
    (fun ε _ => continuous_const.mul (continuous_boxBVKernel.comp
      ((continuous_id.sub continuous_const).div_const ε)))
    (fun ε hε s => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hε)]
      exact (mul_le_mul_of_nonneg_left (hCk _) (inv_pos.2 hε).le).trans
        (le_of_eq (by rw [div_eq_inv_mul])))
    (fun ε hε s hs => by
      have : (s - t) / ε ∉ Icc (0 : ℝ) 1 := fun hy => hs (by
        rw [mem_closedBall, Real.dist_eq, abs_le]
        have h1 := (le_div_iff₀ hε).1 hy.1
        have h2 := (div_le_one hε).1 hy.2
        constructor <;> linarith)
      rw [boxBVKernel_eq_zero this, mul_zero])
    (fun ε hε => integral_boxBVKernel_scaled hε)
    (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have : (0 : ℝ) < ε := hε
      rw [mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith)
  have hconv : ∀ ε : ℝ, ∫ s, ε⁻¹ * boxBVKernel ((s - t) / ε) * f s =
      ∫ s in Ioo 0 T, ε⁻¹ * boxBVKernel ((s - t) / ε) * m s := fun ε => by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Ioo 0 T <;> simp [hf, indicator, hs]
  simp_rw [hconv] at hlim
  have hu := tendsto_nhds_unique_of_eventuallyEq hlim hF heq
  rwa [hf, indicator_of_mem htm] at hu

/-- **Scalar core of the terminal moment identity.** If `m` is integrable on `(0,T)`, then for
almost every `t ∈ (0,T)`: whenever the reflected-ramp averages
`ε⁻¹ ∫_{(0,T)} k((t - s)/ε) m(s) ds` agree for small `ε > 0` with a family `F ε` tending to `ℓ`,
one has `m t = ℓ`. -/
theorem moment_terminal_scalar_ae {T : ℝ} {m : ℝ → ℝ}
    (hmi : Integrable m (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t : ℝ, t ∈ Ioo 0 T → ∀ {F : ℝ → ℝ} {ℓ : ℝ}, Tendsto F (𝓝[>] 0) (𝓝 ℓ) →
      (∀ᶠ ε : ℝ in 𝓝[>] 0,
        ∫ s in Ioo 0 T, ε⁻¹ * boxBVKernel ((t - s) / ε) * m s = F ε) → m t = ℓ := by
  set f : ℝ → ℝ := (Ioo 0 T).indicator m with hf
  have hfl : LocallyIntegrable f volume :=
    ((integrable_indicator_iff measurableSet_Ioo).2 hmi).locallyIntegrable
  obtain ⟨Ck, hCk⟩ := exists_bound_boxBVKernel
  filter_upwards [boxBV_lebesgue_family hfl] with t ht htm F ℓ hF heq
  have hlim := ht (fun ε s => ε⁻¹ * boxBVKernel ((t - s) / ε)) (fun ε => t - ε / 2) Ck
    (fun ε _ => continuous_const.mul (continuous_boxBVKernel.comp
      ((continuous_const.sub continuous_id).div_const ε)))
    (fun ε hε s => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hε)]
      exact (mul_le_mul_of_nonneg_left (hCk _) (inv_pos.2 hε).le).trans
        (le_of_eq (by rw [div_eq_inv_mul])))
    (fun ε hε s hs => by
      have : (t - s) / ε ∉ Icc (0 : ℝ) 1 := fun hy => hs (by
        rw [mem_closedBall, Real.dist_eq, abs_le]
        have h1 := (le_div_iff₀ hε).1 hy.1
        have h2 := (div_le_one hε).1 hy.2
        constructor <;> linarith)
      rw [boxBVKernel_eq_zero this, mul_zero])
    (fun ε hε => by
      have h1 : ∫ s, boxBVKernel ((t - s) / ε) = ∫ y, boxBVKernel (y / ε) :=
        integral_sub_left_eq_self (μ := (volume : Measure ℝ)) (fun y => boxBVKernel (y / ε)) t
      rw [integral_const_mul, h1, Measure.integral_comp_div, integral_boxBVKernel]
      simp [abs_of_pos hε, hε.ne'])
    (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have : (0 : ℝ) < ε := hε
      rw [mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith)
  have hconv : ∀ ε : ℝ, ∫ s, ε⁻¹ * boxBVKernel ((t - s) / ε) * f s =
      ∫ s in Ioo 0 T, ε⁻¹ * boxBVKernel ((t - s) / ε) * m s := fun ε => by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Ioo 0 T <;> simp [hf, indicator, hs]
  simp_rw [hconv] at hlim
  have hu := tendsto_nhds_unique_of_eventuallyEq hlim hF heq
  rwa [hf, indicator_of_mem htm] at hu

section Moments

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ} {u : ℝ × (Fin N → ℝ) → ℝ}
  {g : ℝ × (Fin N → ℝ) → Fin N → ℝ} {τ : SignedMeasure (ℝ × (Fin N → ℝ))}
  {u0 uEnd : (Fin N → ℝ) → ℝ} {uLat : ℝ × (Fin N → ℝ) → ℝ} {χ : (Fin N → ℝ) → ℝ}

/-- The spatial moment `s ↦ ∫_Ω u(s,x) χ(x) dx`. -/
def boxBVMoment (a b : Fin N → ℝ) (u : ℝ × (Fin N → ℝ) → ℝ) (χ : (Fin N → ℝ) → ℝ) (s : ℝ) :
    ℝ :=
  ∫ x, u (s, x) * χ x ∂boxMeasure a b

/-- The moments of an integrable function against a continuous test are integrable in time. -/
theorem boxBV_integrable_moment (hu : Integrable u (boxCylinderMeasure a b T))
    (hχ : Continuous χ) : Integrable (boxBVMoment a b u χ) (volume.restrict (Ioo 0 T)) := by
  have hi : Integrable (fun z : ℝ × (Fin N → ℝ) => u z * χ z.2) (boxCylinderMeasure a b T) :=
    boxBV_integrable_mul_continuous a b T hu (hχ.comp continuous_snd)
  rw [boxCylinderMeasure_eq_prod] at hi
  exact hi.integral_prod_left

/-- Fubini: the pairing of `u` with `ρ(s) χ(x)` over the cylinder is the time integral of the
moment against `ρ`. -/
theorem boxBV_integral_cyl_mul_time (hu : Integrable u (boxCylinderMeasure a b T))
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hχ : Continuous χ) :
    ∫ z, u z * (ρ z.1 * χ z.2) ∂boxCylinderMeasure a b T =
      ∫ s in Ioo 0 T, ρ s * boxBVMoment a b u χ s := by
  have hi : Integrable (fun z : ℝ × (Fin N → ℝ) => u z * (ρ z.1 * χ z.2))
      (boxCylinderMeasure a b T) :=
    boxBV_integrable_mul_continuous a b T hu
      ((hρ.comp continuous_fst).mul (hχ.comp continuous_snd))
  rw [boxCylinderMeasure_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [boxBVMoment]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  ring

/-- The `t`-derivative of a product `ρ(t) χ(x)` is `ρ'(t) χ(x)`. -/
theorem boxBV_fderiv_time_mul {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) (hχ : ContDiff ℝ 1 χ)
    (z : ℝ × (Fin N → ℝ)) :
    fderiv ℝ (fun w : ℝ × (Fin N → ℝ) => ρ w.1 * χ w.2) z (1, 0) = deriv ρ z.1 * χ z.2 := by
  have hφ : ContDiff ℝ 1 (fun w : ℝ × (Fin N → ℝ) => ρ w.1 * χ w.2) :=
    (hρ.comp contDiff_fst).mul (hχ.comp contDiff_snd)
  have h1 : HasDerivAt (fun s => ρ s * χ z.2) (fderiv ℝ (fun w : ℝ × (Fin N → ℝ) =>
      ρ w.1 * χ w.2) z (1, 0)) z.1 := by
    have := (hφ.differentiable one_ne_zero (z.1, z.2)).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun s => ρ s * χ z.2) (deriv ρ z.1 * χ z.2) z.1 :=
    ((hρ.differentiable one_ne_zero z.1).hasDerivAt).mul_const _
  exact h1.unique h2

theorem deriv_boxBVRamp_shift (t ε s : ℝ) :
    deriv (fun s => boxBVRamp ((s - t) / ε)) s = -(ε⁻¹ * boxBVKernel ((s - t) / ε)) := by
  have h1 : HasDerivAt (fun s : ℝ => (s - t) / ε) (1 / ε) s :=
    ((hasDerivAt_id s).sub_const t).div_const ε
  have hr : HasDerivAt boxBVRamp (deriv boxBVRamp ((s - t) / ε)) ((s - t) / ε) :=
    ((contDiff_boxBVRamp.differentiable one_ne_zero) ((s - t) / ε)).hasDerivAt
  have h2 := hr.comp s h1
  have h3 : deriv (fun s : ℝ => boxBVRamp ((s - t) / ε)) s =
      deriv boxBVRamp ((s - t) / ε) * (1 / ε) := h2.deriv
  rw [h3]
  simp only [boxBVKernel]
  ring

theorem deriv_boxBVRamp_reflect (t ε s : ℝ) :
    deriv (fun s => boxBVRamp ((t - s) / ε)) s = ε⁻¹ * boxBVKernel ((t - s) / ε) := by
  have h1 : HasDerivAt (fun s : ℝ => (t - s) / ε) (-1 / ε) s :=
    ((hasDerivAt_id s).const_sub t).div_const ε
  have hr : HasDerivAt boxBVRamp (deriv boxBVRamp ((t - s) / ε)) ((t - s) / ε) :=
    ((contDiff_boxBVRamp.differentiable one_ne_zero) ((t - s) / ε)).hasDerivAt
  have h2 := hr.comp s h1
  have h3 : deriv (fun s : ℝ => boxBVRamp ((t - s) / ε)) s =
      deriv boxBVRamp ((t - s) / ε) * (-1 / ε) := h2.deriv
  rw [h3]
  simp only [boxBVKernel]
  ring

namespace HasBoxBV

/-- **Initial identity at a time `t`.** For `0 ≤ t`, `0 < ε`, `t + ε ≤ T`:
`∫ ε⁻¹ κ((s - t)/ε) m_χ(s) ds = ∫ u0 χ + ∫ ramp((s - t)/ε) χ dτ`. -/
theorem shifted_initial_identity (h : HasBoxBV a b T u g τ u0 uEnd uLat) {t ε : ℝ} (ht : 0 ≤ t)
    (hε : 0 < ε) (hεT : t + ε ≤ T) (hχ : ContDiff ℝ 1 χ) :
    ∫ s in Ioo 0 T, ε⁻¹ * boxBVKernel ((s - t) / ε) * boxBVMoment a b u χ s =
      (∫ x, u0 x * χ x ∂boxMeasure a b) +
        ∫ᵛ z, (boxBVRamp ((z.1 - t) / ε) * χ z.2) ∂•τ := by
  have hρ : ContDiff ℝ 1 (fun s : ℝ => boxBVRamp ((s - t) / ε)) :=
    contDiff_boxBVRamp.comp ((contDiff_id.sub contDiff_const).div_const ε)
  have hφ : ContDiff ℝ 1 (fun w : ℝ × (Fin N → ℝ) => boxBVRamp ((w.1 - t) / ε) * χ w.2) :=
    (hρ.comp contDiff_fst).mul (hχ.comp contDiff_snd)
  have e := h.green_time _ hφ
  have hT : boxBVRamp ((T - t) / ε) = 0 := boxBVRamp_eq_zero ((one_le_div hε).2 (by linarith))
  have h0 : boxBVRamp ((0 - t) / ε) = 1 :=
    boxBVRamp_eq_one (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  simp only [hT, h0, zero_mul, mul_zero, integral_zero, one_mul, add_zero] at e
  simp_rw [boxBV_fderiv_time_mul hρ hχ, deriv_boxBVRamp_shift] at e
  have hK : Continuous fun s : ℝ => ε⁻¹ * boxBVKernel ((s - t) / ε) :=
    continuous_const.mul (continuous_boxBVKernel.comp
      ((continuous_id.sub continuous_const).div_const ε))
  have hF : ∫ z, u z * ((ε⁻¹ * boxBVKernel ((z.1 - t) / ε)) * χ z.2) ∂boxCylinderMeasure a b T =
      ∫ s in Ioo 0 T, ε⁻¹ * boxBVKernel ((s - t) / ε) * boxBVMoment a b u χ s :=
    boxBV_integral_cyl_mul_time h.integrable_u hK hχ.continuous
  have hneg : ∫ z, u z * (-(ε⁻¹ * boxBVKernel ((z.1 - t) / ε)) * χ z.2) ∂boxCylinderMeasure a b T =
      -(∫ z, u z * ((ε⁻¹ * boxBVKernel ((z.1 - t) / ε)) * χ z.2) ∂boxCylinderMeasure a b T) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    ring
  rw [← hF]
  linarith

/-- **Terminal identity at a time `t`.** For `0 < ε ≤ t ≤ T`:
`∫ ε⁻¹ κ((t - s)/ε) m_χ(s) ds = ∫ uEnd χ - ∫ ramp((t - s)/ε) χ dτ`. -/
theorem shifted_terminal_identity (h : HasBoxBV a b T u g τ u0 uEnd uLat) {t ε : ℝ} (htT : t ≤ T)
    (hε : 0 < ε) (hεt : ε ≤ t) (hχ : ContDiff ℝ 1 χ) :
    ∫ s in Ioo 0 T, ε⁻¹ * boxBVKernel ((t - s) / ε) * boxBVMoment a b u χ s =
      (∫ x, uEnd x * χ x ∂boxMeasure a b) -
        ∫ᵛ z, (boxBVRamp ((t - z.1) / ε) * χ z.2) ∂•τ := by
  have hρ : ContDiff ℝ 1 (fun s : ℝ => boxBVRamp ((t - s) / ε)) :=
    contDiff_boxBVRamp.comp ((contDiff_const.sub contDiff_id).div_const ε)
  have hφ : ContDiff ℝ 1 (fun w : ℝ × (Fin N → ℝ) => boxBVRamp ((t - w.1) / ε) * χ w.2) :=
    (hρ.comp contDiff_fst).mul (hχ.comp contDiff_snd)
  have e := h.green_time _ hφ
  have h0 : boxBVRamp (t / ε) = 0 := boxBVRamp_eq_zero ((one_le_div hε).2 hεt)
  have hT : boxBVRamp ((t - T) / ε) = 1 :=
    boxBVRamp_eq_one (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  simp only [hT, h0, zero_mul, mul_zero, integral_zero, one_mul, sub_zero] at e
  simp_rw [boxBV_fderiv_time_mul hρ hχ, deriv_boxBVRamp_reflect] at e
  have hK : Continuous fun s : ℝ => ε⁻¹ * boxBVKernel ((t - s) / ε) :=
    continuous_const.mul (continuous_boxBVKernel.comp
      ((continuous_const.sub continuous_id).div_const ε))
  have hF : ∫ z, u z * ((ε⁻¹ * boxBVKernel ((t - z.1) / ε)) * χ z.2) ∂boxCylinderMeasure a b T =
      ∫ s in Ioo 0 T, ε⁻¹ * boxBVKernel ((t - s) / ε) * boxBVMoment a b u χ s :=
    boxBV_integral_cyl_mul_time h.integrable_u hK hχ.continuous
  rw [← hF]
  linarith

/-- **Limits of pairings against `τ`.** If `R ε` are continuous, bounded by `1`, and converge
pointwise to a measurable `L` as `ε → 0+`, then `∫ R ε(s) χ(x) dτ → ∫ L(s) χ(x) dτ`. -/
theorem tendsto_pairing (h : HasBoxBV a b T u g τ u0 uEnd uLat) (hχ : Continuous χ)
    {R : ℝ → ℝ → ℝ} {L : ℝ → ℝ} (hRc : ∀ ε, Continuous (R ε)) (hR : ∀ ε t, |R ε t| ≤ 1)
    (hL : Measurable L) (hlim : ∀ t, Tendsto (fun ε => R ε t) (𝓝[>] 0) (𝓝 (L t))) :
    Tendsto (fun ε : ℝ => ∫ᵛ z, (R ε z.1 * χ z.2) ∂•τ) (𝓝[>] 0)
      (𝓝 (∫ᵛ z, (L z.1 * χ z.2) ∂•τ)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
    hχ.continuousOn
  set j := τ.toJordanDecomposition with hj
  have hvar : τ.variation = j.posPart + j.negPart := by
    rw [← SignedMeasure.totalVariation_eq_variation]; rfl
  have hcyl := h.variation_compl_eq_zero
  have hP : j.posPart (boxCylinder a b T)ᶜ = 0 := le_antisymm
    ((Measure.le_iff'.1 (Measure.le_add_right le_rfl) _).trans (by rw [← hvar, hcyl])) bot_le
  have hM : j.negPart (boxCylinder a b T)ᶜ = 0 := le_antisymm
    ((Measure.le_iff'.1 (Measure.le_add_left le_rfl) _).trans (by rw [← hvar, hcyl])) bot_le
  have hL1 : ∀ t, |L t| ≤ 1 := fun t => le_of_tendsto' (hlim t).abs fun ε => hR ε t
  have hae : ∀ᵐ z ∂τ.variation, z ∈ boxCylinder a b T := by rw [ae_iff]; exact hcyl
  have hbd : ∀ z ∈ boxCylinder a b T, |χ z.2| ≤ C ⊔ 0 := fun z hz => by
    have := hC z.2 (boxOpen_subset_Icc a b hz.2)
    rw [Real.norm_eq_abs] at this
    exact this.trans le_sup_left
  have hLi : Integrable (fun z : ℝ × (Fin N → ℝ) => L z.1 * χ z.2) τ.variation := by
    refine Integrable.of_bound ((hL.comp measurable_fst).mul
      (hχ.measurable.comp measurable_snd)).aestronglyMeasurable (C ⊔ 0) ?_
    filter_upwards [hae] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    calc |L z.1| * |χ z.2| ≤ 1 * (C ⊔ 0) :=
          mul_le_mul (hL1 _) (hbd z hz) (abs_nonneg _) zero_le_one
      _ = C ⊔ 0 := one_mul _
  have hRi : ∀ ε, Integrable (fun z : ℝ × (Fin N → ℝ) => R ε z.1 * χ z.2) τ.variation :=
    fun ε => boxBV_integrable_variation_of_continuous a b T hcyl
      ((hRc ε).comp continuous_fst |>.mul (hχ.comp continuous_snd))
  have key : ∀ ν : Measure (ℝ × (Fin N → ℝ)), IsFiniteMeasure ν →
      ν (boxCylinder a b T)ᶜ = 0 →
      Tendsto (fun ε : ℝ => ∫ z, R ε z.1 * χ z.2 ∂ν) (𝓝[>] 0)
        (𝓝 (∫ z, L z.1 * χ z.2 ∂ν)) := by
    intro ν _ hν
    have hae' : ∀ᵐ z ∂ν, z ∈ boxCylinder a b T := by rw [ae_iff]; exact hν
    refine tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := 𝓝[>] (0 : ℝ))
      (F := fun ε z => R ε z.1 * χ z.2) (f := fun z => L z.1 * χ z.2)
      (bound := fun _ => C ⊔ 0)
      (Eventually.of_forall fun ε =>
        ((hRc ε).comp continuous_fst |>.mul (hχ.comp continuous_snd)).aestronglyMeasurable)
      (Eventually.of_forall fun ε => ?_) (integrable_const _) ?_
    · filter_upwards [hae'] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      calc |R ε z.1| * |χ z.2| ≤ 1 * (C ⊔ 0) :=
            mul_le_mul (hR ε z.1) (hbd z hz) (abs_nonneg _) zero_le_one
        _ = C ⊔ 0 := one_mul _
    · exact Eventually.of_forall fun z => (hlim z.1).mul_const (χ z.2)
  have eR : ∀ ε : ℝ, ∫ᵛ z, (R ε z.1 * χ z.2) ∂•τ =
      (∫ z, R ε z.1 * χ z.2 ∂j.posPart) - ∫ z, R ε z.1 * χ z.2 ∂j.negPart := fun ε =>
    integral_signed_eq_jordan τ (hRi ε)
  have eL : ∫ᵛ z, (L z.1 * χ z.2) ∂•τ =
      (∫ z, L z.1 * χ z.2 ∂j.posPart) - ∫ z, L z.1 * χ z.2 ∂j.negPart :=
    integral_signed_eq_jordan τ hLi
  simp_rw [eR, eL]
  exact (key j.posPart inferInstance hP).sub (key j.negPart inferInstance hM)

/-- The indicator of `Iic t`, as a function of time. -/
theorem tendsto_ramp_shift (t s : ℝ) :
    Tendsto (fun ε : ℝ => boxBVRamp ((s - t) / ε)) (𝓝[>] 0)
      (𝓝 ((Iic t).indicator (fun _ => (1 : ℝ)) s)) := by
  by_cases hs : s ≤ t
  · rw [indicator_of_mem (show s ∈ Iic t from hs)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (boxBVRamp_eq_one (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (show (0 : ℝ) < ε from hε).le)).symm
  · rw [indicator_of_notMem (show s ∉ Iic t from hs)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < s - t by linarith)] with ε hε
    exact (boxBVRamp_eq_zero ((one_le_div hε.1).2 hε.2.le)).symm

/-- The indicator of `Ici t`, as a limit of reflected ramps. -/
theorem tendsto_ramp_reflect (t s : ℝ) :
    Tendsto (fun ε : ℝ => boxBVRamp ((t - s) / ε)) (𝓝[>] 0)
      (𝓝 ((Ici t).indicator (fun _ => (1 : ℝ)) s)) := by
  by_cases hs : t ≤ s
  · rw [indicator_of_mem (show s ∈ Ici t from hs)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (boxBVRamp_eq_one (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (show (0 : ℝ) < ε from hε).le)).symm
  · rw [indicator_of_notMem (show s ∉ Ici t from hs)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t - s by linarith)] with ε hε
    exact (boxBVRamp_eq_zero ((one_le_div hε.1).2 hε.2.le)).symm

/-- **Initial moment identity.** For almost every `t ∈ (0,T)` and every `C¹` test `χ`,
`∫_Ω u(t,x) χ(x) dx = ∫_Ω u0 χ + ∫_{s ≤ t} χ(x) dτ(s,x)`. -/
theorem moment_initial_ae (h : HasBoxBV a b T u g τ u0 uEnd uLat) (hχ : ContDiff ℝ 1 χ) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      boxBVMoment a b u χ t = (∫ x, u0 x * χ x ∂boxMeasure a b) +
        ∫ᵛ z in Prod.fst ⁻¹' Iic t, χ z.2 ∂•τ := by
  set m := boxBVMoment a b u χ with hm
  have hmi : Integrable m (volume.restrict (Ioo 0 T)) :=
    boxBV_integrable_moment h.integrable_u hχ.continuous
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [moment_initial_scalar_ae hmi] with t ht htm
  have hL : Measurable ((Iic t).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator measurableSet_Iic
  have hpair := h.tendsto_pairing hχ.continuous (R := fun ε s => boxBVRamp ((s - t) / ε))
    (L := (Iic t).indicator fun _ => (1 : ℝ))
    (fun ε => contDiff_boxBVRamp.continuous.comp ((continuous_id.sub continuous_const).div_const ε))
    (fun ε s => by
      have := boxBVRamp_mem_Icc ((s - t) / ε)
      rw [abs_le]; constructor <;> linarith [this.1, this.2])
    hL (tendsto_ramp_shift t)
  have hpair' := hpair.const_add (∫ x, u0 x * χ x ∂boxMeasure a b)
  have heq : (fun ε : ℝ => ∫ s in Ioo 0 T, ε⁻¹ * boxBVKernel ((s - t) / ε) * m s) =ᶠ[𝓝[>] 0]
      fun ε => (∫ x, u0 x * χ x ∂boxMeasure a b) +
        ∫ᵛ z, (boxBVRamp ((z.1 - t) / ε) * χ z.2) ∂•τ := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < T - t by linarith [htm.2])] with ε hε
    exact h.shifted_initial_identity htm.1.le hε.1 (by linarith [hε.2]) hχ
  have hu := ht htm hpair' heq
  have hind : (fun z : ℝ × (Fin N → ℝ) => (Iic t).indicator (fun _ => (1 : ℝ)) z.1 * χ z.2) =
      (Prod.fst ⁻¹' Iic t).indicator (fun z => χ z.2) := by
    ext z
    by_cases hz : z.1 ∈ Iic t <;> simp [indicator, hz]
  rw [hind, VectorMeasure.integral_indicator (measurable_fst measurableSet_Iic)] at hu
  exact hu

/-- **Terminal moment identity.** For almost every `t ∈ (0,T)` and every `C¹` test `χ`,
`∫_Ω u(t,x) χ(x) dx = ∫_Ω uEnd χ - ∫_{s ≥ t} χ(x) dτ(s,x)`. -/
theorem moment_terminal_ae (h : HasBoxBV a b T u g τ u0 uEnd uLat) (hχ : ContDiff ℝ 1 χ) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      boxBVMoment a b u χ t = (∫ x, uEnd x * χ x ∂boxMeasure a b) -
        ∫ᵛ z in Prod.fst ⁻¹' Ici t, χ z.2 ∂•τ := by
  set m := boxBVMoment a b u χ with hm
  have hmi : Integrable m (volume.restrict (Ioo 0 T)) :=
    boxBV_integrable_moment h.integrable_u hχ.continuous
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [moment_terminal_scalar_ae hmi] with t ht htm
  have hL : Measurable ((Ici t).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator measurableSet_Ici
  have hpair := h.tendsto_pairing hχ.continuous (R := fun ε s => boxBVRamp ((t - s) / ε))
    (L := (Ici t).indicator fun _ => (1 : ℝ))
    (fun ε => contDiff_boxBVRamp.continuous.comp ((continuous_const.sub continuous_id).div_const ε))
    (fun ε s => by
      have := boxBVRamp_mem_Icc ((t - s) / ε)
      rw [abs_le]; constructor <;> linarith [this.1, this.2])
    hL (tendsto_ramp_reflect t)
  have hpair' := hpair.const_sub (∫ x, uEnd x * χ x ∂boxMeasure a b)
  have heq : (fun ε : ℝ => ∫ s in Ioo 0 T, ε⁻¹ * boxBVKernel ((t - s) / ε) * m s) =ᶠ[𝓝[>] 0]
      fun ε => (∫ x, uEnd x * χ x ∂boxMeasure a b) -
        ∫ᵛ z, (boxBVRamp ((t - z.1) / ε) * χ z.2) ∂•τ := by
    filter_upwards [Ioo_mem_nhdsGT htm.1] with ε hε
    exact h.shifted_terminal_identity htm.2.le hε.1 hε.2.le hχ
  have hu := ht htm hpair' heq
  have hind : (fun z : ℝ × (Fin N → ℝ) => (Ici t).indicator (fun _ => (1 : ℝ)) z.1 * χ z.2) =
      (Prod.fst ⁻¹' Ici t).indicator (fun z => χ z.2) := by
    ext z
    by_cases hz : z.1 ∈ Ici t <;> simp [indicator, hz]
  rw [hind, VectorMeasure.integral_indicator (measurable_fst measurableSet_Ici)] at hu
  exact hu

end HasBoxBV

end Moments

end

end AnalysisBase.BoundedVariation
