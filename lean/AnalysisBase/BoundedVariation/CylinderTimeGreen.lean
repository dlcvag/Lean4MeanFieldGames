/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderTimeTraces
import AnalysisBase.BoundedVariation.CylinderSobolevBridge

/-!
# The Green formula in time on the periodic cylinder

For `u ∈ L¹((0,T) × 𝕋ᵈ)` whose weak time derivative is a finite signed measure `τ` carried by the
open cylinder, and any averaged `L¹` traces `a`, `b` of `u` at the two time faces, every periodic
`C¹` test function `φ`, with no condition at the faces, satisfies

`∫ u ∂ₜφ + ∫ φ dτ = ∫ b φ(T) - ∫ a φ(0)`.

The proof cuts `φ` off near the two faces with smooth ramps; the ramp derivatives are approximate
identities that see exactly the traces.

* `AnalysisBase.BoundedVariation.stepDeriv`: the derivative of the smooth step, a smooth bump of
  integral one.
* `AnalysisBase.BoundedVariation.layer_tendsto`: weights of a layer of width `ε` converge to the
  value of a function whose average over the layer tends to it.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Step

/-- The derivative of the smooth step `Real.smoothTransition`, a smooth bump supported in `[0,1]`
with integral one. -/
def stepDeriv (r : ℝ) : ℝ := deriv Real.smoothTransition r

theorem contDiff_step : ContDiff ℝ 1 Real.smoothTransition :=
  Real.smoothTransition.contDiff

theorem hasDerivAt_step (r : ℝ) : HasDerivAt Real.smoothTransition (stepDeriv r) r :=
  ((contDiff_step.differentiable (by simp)) r).hasDerivAt

theorem continuous_stepDeriv : Continuous stepDeriv :=
  contDiff_step.continuous_deriv le_rfl

theorem stepDeriv_nonneg (r : ℝ) : 0 ≤ stepDeriv r :=
  Real.smoothTransition.monotone.deriv_nonneg

theorem stepDeriv_eq_zero {r : ℝ} (hr : r ∉ Icc (0 : ℝ) 1) : stepDeriv r = 0 := by
  rcases not_and_or.mp hr with h | h
  · have h : r < 0 := by simpa using h
    have : Real.smoothTransition =ᶠ[nhds r] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with x hx
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
    simpa [stepDeriv] using this.deriv_eq
  · have h : 1 < r := by simpa using h
    have : Real.smoothTransition =ᶠ[nhds r] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      exact Real.smoothTransition.one_of_one_le (le_of_lt hx)
    simpa [stepDeriv] using this.deriv_eq

theorem integral_stepDeriv : ∫ r, stepDeriv r = 1 := by
  have h1 : ∫ r in (-1 : ℝ)..2, stepDeriv r =
      Real.smoothTransition 2 - Real.smoothTransition (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_step r)
      (continuous_stepDeriv.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (by norm_num)] at h1
  rw [Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num)] at h1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-1 : ℝ) 2)]
  · simpa using h1
  · intro r hr
    apply stepDeriv_eq_zero
    intro h
    exact hr ⟨by linarith [h.1], by linarith [h.2]⟩

theorem exists_bound_stepDeriv : ∃ K : ℝ, ∀ r, stepDeriv r ≤ K := by
  have hs : HasCompactSupport stepDeriv := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_
    intro r hr
    exact stepDeriv_eq_zero hr
  obtain ⟨K, hK⟩ := hs.exists_bound_of_continuous continuous_stepDeriv
  exact ⟨K, fun r => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hK r)⟩

/-- A ramp of width `ε` starting at `c`. -/
def ramp (c ε t : ℝ) : ℝ := Real.smoothTransition ((t - c) / ε)

theorem contDiff_ramp (c ε : ℝ) : ContDiff ℝ 1 (ramp c ε) :=
  contDiff_step.comp ((contDiff_id.sub contDiff_const).div_const ε)

theorem hasDerivAt_ramp (c ε t : ℝ) :
    HasDerivAt (ramp c ε) (ε⁻¹ * stepDeriv ((t - c) / ε)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t - c) / ε) (1 / ε) t :=
    ((hasDerivAt_id t).sub_const c).div_const ε
  have h2 := (hasDerivAt_step ((t - c) / ε)).comp t h1
  have h3 : ε⁻¹ * stepDeriv ((t - c) / ε) = stepDeriv ((t - c) / ε) * (1 / ε) := by ring
  rw [h3]
  exact h2

end Step

section Layer

/-- **Approximate identities.** Let `ω_ε(t) = ε⁻¹ κ((t - c ε)/ε)` for a bump `κ ≥ 0` of integral one
supported in `[0,1]`, so that `ω_ε` has mass one on the layer `[c ε, c ε + ε] ⊆ (0,T)`. If the
average of `|Γ - L|` over the layer tends to `0`, then `∫ ω_ε Γ → L`. -/
theorem layer_tendsto {T K : ℝ} (κ : ℝ → ℝ) (hκc : Continuous κ) (hκ0 : ∀ r, 0 ≤ κ r)
    (hκK : ∀ r, κ r ≤ K) (hκs : ∀ r, r ∉ Icc (0 : ℝ) 1 → κ r = 0) (hκ1 : ∫ r, κ r = 1)
    (Γ : ℝ → ℝ) (L : ℝ) (hΓ : Integrable Γ (volume.restrict (Ioo 0 T))) (c : ℝ → ℝ)
    (hsub : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Icc (c ε) (c ε + ε) ⊆ Ioo 0 T)
    (havg : Tendsto (fun ε => ε⁻¹ * ∫ t in Icc (c ε) (c ε + ε), |Γ t - L|) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => ∫ t in Ioo 0 T, ε⁻¹ * κ ((t - c ε) / ε) * Γ t) (𝓝[>] 0) (𝓝 L) := by
  have hK0 : 0 ≤ K := (hκ0 0).trans (hκK 0)
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖(∫ t in Ioo 0 T, ε⁻¹ * κ ((t - c ε) / ε) * Γ t) - L‖ ≤
        K * (ε⁻¹ * ∫ t in Icc (c ε) (c ε + ε), |Γ t - L|) := by
    filter_upwards [hsub, self_mem_nhdsWithin] with ε hε hεpos
    have hεpos : 0 < ε := hεpos
    set ω : ℝ → ℝ := fun t => ε⁻¹ * κ ((t - c ε) / ε) with hω
    have hω0 : ∀ t, 0 ≤ ω t := fun t => mul_nonneg (inv_nonneg.mpr hεpos.le) (hκ0 _)
    have hωK : ∀ t, ω t ≤ ε⁻¹ * K := fun t =>
      mul_le_mul_of_nonneg_left (hκK _) (inv_nonneg.mpr hεpos.le)
    have hωc : Continuous ω := by
      refine continuous_const.mul (hκc.comp ?_)
      exact (continuous_id.sub continuous_const).div_const ε
    have hωs : ∀ t, t ∉ Icc (c ε) (c ε + ε) → ω t = 0 := by
      intro t ht
      simp only [hω]
      rw [hκs, mul_zero]
      intro h
      apply ht
      refine ⟨?_, ?_⟩
      · have := (mul_le_mul_of_nonneg_right h.1 hεpos.le)
        rw [zero_mul, div_mul_cancel₀ _ hεpos.ne'] at this
        linarith
      · have := (mul_le_mul_of_nonneg_right h.2 hεpos.le)
        rw [one_mul, div_mul_cancel₀ _ hεpos.ne'] at this
        linarith
    have hωT : ∀ t, t ∉ Ioo 0 T → ω t = 0 := fun t ht => hωs t fun h => ht (hε h)
    have hmass : ∫ t in Ioo 0 T, ω t = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hωT]
      simp only [hω]
      rw [integral_const_mul]
      have h1 : ∫ t, κ ((t - c ε) / ε) = ∫ t, κ (t / ε) :=
        integral_sub_right_eq_self (fun t => κ (t / ε)) (c ε)
      rw [h1, Measure.integral_comp_div κ ε, hκ1, smul_eq_mul, abs_of_pos hεpos, mul_one,
        inv_mul_cancel₀ hεpos.ne']
    have hωΓ : Integrable (fun t => ω t * Γ t) (volume.restrict (Ioo 0 T)) := by
      have := hΓ.bdd_mul (c := ε⁻¹ * K) hωc.aestronglyMeasurable
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hω0 t)]; exact hωK t)
      exact this
    have hH : Integrable (fun t => |Γ t - L|) (volume.restrict (Ioo 0 T)) :=
      (hΓ.sub (integrable_const L)).abs
    have hωL : Integrable ω (volume.restrict (Ioo 0 T)) :=
      (integrable_const (ε⁻¹ * K)).mono' hωc.aestronglyMeasurable
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hω0 t)]
          exact hωK t)
    have hdiff : (∫ t in Ioo 0 T, ω t * Γ t) - L = ∫ t in Ioo 0 T, ω t * (Γ t - L) := by
      have h1 : ∫ t in Ioo 0 T, ω t * (Γ t - L) =
          (∫ t in Ioo 0 T, ω t * Γ t) - ∫ t in Ioo 0 T, ω t * L := by
        rw [← integral_sub hωΓ (hωL.mul_const L)]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [mul_sub]
      rw [h1, integral_mul_const, hmass, one_mul]
    rw [hdiff]
    have hωabs : Integrable (fun t => ω t * |Γ t - L|) (volume.restrict (Ioo 0 T)) := by
      have := hH.bdd_mul (c := ε⁻¹ * K) hωc.aestronglyMeasurable
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hω0 t)]; exact hωK t)
      simpa [mul_comm] using this
    have hind : Integrable (fun t => (ε⁻¹ * K) * (Icc (c ε) (c ε + ε)).indicator
        (fun t => |Γ t - L|) t) (volume.restrict (Ioo 0 T)) :=
      (hH.indicator measurableSet_Icc).const_mul _
    calc ‖∫ t in Ioo 0 T, ω t * (Γ t - L)‖
        ≤ ∫ t in Ioo 0 T, ‖ω t * (Γ t - L)‖ := norm_integral_le_integral_norm _
      _ = ∫ t in Ioo 0 T, ω t * |Γ t - L| := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          beta_reduce
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hω0 t)]
      _ ≤ ∫ t in Ioo 0 T, (ε⁻¹ * K) * (Icc (c ε) (c ε + ε)).indicator
            (fun t => |Γ t - L|) t := by
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun t => mul_nonneg (hω0 t) (abs_nonneg _)) hind
            (Eventually.of_forall fun t => ?_)
          beta_reduce
          by_cases ht : t ∈ Icc (c ε) (c ε + ε)
          · rw [indicator_of_mem ht]
            exact mul_le_mul_of_nonneg_right (hωK t) (abs_nonneg _)
          · rw [hωs t ht, indicator_of_notMem ht]
            simp
      _ = K * (ε⁻¹ * ∫ t in Icc (c ε) (c ε + ε), |Γ t - L|) := by
          rw [integral_const_mul, setIntegral_indicator measurableSet_Icc,
            inter_eq_right.mpr hε]
          ring
  have hzero : Tendsto (fun ε => (∫ t in Ioo 0 T, ε⁻¹ * κ ((t - c ε) / ε) * Γ t) - L)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' hbound ?_
    simpa using havg.const_mul K
  exact tendsto_sub_nhds_zero_iff.mp hzero

end Layer

section Test

variable {d : ℕ}

/-- A compact Euclidean set containing every cell representative of the torus. -/
theorem exists_compact_section (d : ℕ) :
    ∃ Kc : Set (EuclideanSpace ℝ (Fin d)), IsCompact Kc ∧
      ∀ x : UnitAddTorus (Fin d), torusSection d x ∈ Kc := by
  let K : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  refine ⟨(WithLp.toLp 2) '' K,
    hK.image (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous, fun x => ?_⟩
  refine ⟨WithLp.ofLp (torusSection d x), ?_, rfl⟩
  exact fun i _ => ⟨(torusSection_mem_cell d x i).1.le, (torusSection_mem_cell d x i).2⟩

/-- A periodic test is bounded on the closed cylinder. -/
theorem test_bound (φ : C1PeriodicTest d) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ x, |φ.toCylinder (t, x)| ≤ M := by
  obtain ⟨Kc, hKc, hmem⟩ := exists_compact_section d
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hKc
    |>.exists_bound_of_continuousOn φ.contDiff.continuous.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ht x => ?_⟩
  have := hM (t, torusSection d x) ⟨ht, hmem x⟩
  exact (by simpa [Real.norm_eq_abs] using this : |φ (t, torusSection d x)| ≤ M).trans
    (le_max_left _ _)

/-- A periodic test is uniformly continuous in time on the closed cylinder. -/
theorem test_modulus (φ : C1PeriodicTest d) {T t0 : ℝ} (ht0 : t0 ∈ Icc 0 T) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ t ∈ Icc 0 T, |t - t0| < δ → ∀ x,
      |φ.toCylinder (t, x) - φ.toCylinder (t0, x)| ≤ η := by
  obtain ⟨Kc, hKc, hmem⟩ := exists_compact_section d
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ Kc) := isCompact_Icc.prod hKc
  have huc := hK.uniformContinuousOn_of_continuous φ.contDiff.continuous.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨δ, hδ, fun t ht htd x => ?_⟩
  have := h (t, torusSection d x) ⟨ht, hmem x⟩ (t0, torusSection d x) ⟨ht0, hmem x⟩
    (by rw [Prod.dist_eq, dist_self, Real.dist_eq]; exact max_lt htd hδ)
  rw [Real.dist_eq] at this
  exact this.le

/-- The `C¹` periodic test `χ(t) φ(t,x)`. -/
def cutTest (φ : C1PeriodicTest d) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) : C1PeriodicTest d where
  toFun p := χ p.1 * φ p
  contDiff := (hχ.comp contDiff_fst).mul φ.contDiff
  periodic t k x := by
    simp only
    have := φ.periodic t k x
    simp only at this
    rw [this]

theorem cutTest_toCylinder (φ : C1PeriodicTest d) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ)
    (z : ℝ × UnitAddTorus (Fin d)) :
    (cutTest φ χ hχ).toCylinder z = χ z.1 * φ.toCylinder z := rfl

theorem cutTest_timeDeriv (φ : C1PeriodicTest d) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ)
    (z : ℝ × UnitAddTorus (Fin d)) :
    (cutTest φ χ hχ).timeDeriv z =
      deriv χ z.1 * φ.toCylinder z + χ z.1 * φ.timeDeriv z := by
  have h₁ := (cutTest φ χ hχ).hasDerivAt_time z.2 z.1
  have h₂ : HasDerivAt (fun s => χ s * φ.toCylinder (s, z.2))
      (deriv χ z.1 * φ.toCylinder (z.1, z.2) + χ z.1 * φ.timeDeriv (z.1, z.2)) z.1 :=
    ((hχ.differentiable (by simp) z.1).hasDerivAt).mul (φ.hasDerivAt_time z.2 z.1)
  exact h₁.unique h₂

end Test

section Cutoff

/-- The cutoff vanishing near both faces: `1` on `[2ε, T - 2ε]`, `0` outside `[ε, T - ε]`. -/
def cutoff (T ε t : ℝ) : ℝ := ramp ε ε t - ramp (T - 2 * ε) ε t

theorem contDiff_cutoff (T ε : ℝ) : ContDiff ℝ 1 (cutoff T ε) :=
  (contDiff_ramp ε ε).sub (contDiff_ramp (T - 2 * ε) ε)

theorem deriv_cutoff (T ε t : ℝ) :
    deriv (cutoff T ε) t =
      ε⁻¹ * stepDeriv ((t - ε) / ε) - ε⁻¹ * stepDeriv ((t - (T - 2 * ε)) / ε) :=
  ((hasDerivAt_ramp ε ε t).sub (hasDerivAt_ramp (T - 2 * ε) ε t)).deriv

theorem abs_cutoff_le (T ε t : ℝ) : |cutoff T ε t| ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg ((t - ε) / ε)
  have h2 := Real.smoothTransition.le_one ((t - ε) / ε)
  have h3 := Real.smoothTransition.nonneg ((t - (T - 2 * ε)) / ε)
  have h4 := Real.smoothTransition.le_one ((t - (T - 2 * ε)) / ε)
  rw [abs_le]
  unfold cutoff ramp
  constructor <;> linarith

theorem cutoff_zero {T ε : ℝ} (hε : 0 < ε) (h : 2 * ε ≤ T) : cutoff T ε 0 = 0 := by
  unfold cutoff ramp
  rw [Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.zero_of_nonpos, sub_zero]
  · rw [div_nonpos_iff]; right; exact ⟨by linarith, hε.le⟩
  · rw [div_nonpos_iff]; right; exact ⟨by linarith, hε.le⟩

theorem cutoff_top {T ε : ℝ} (hε : 0 < ε) (h : 2 * ε ≤ T) : cutoff T ε T = 0 := by
  unfold cutoff ramp
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, sub_self]
  · rw [le_div_iff₀ hε]; linarith
  · rw [le_div_iff₀ hε]; linarith

theorem eventually_cutoff_eq_one {T t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), cutoff T ε t = 1 := by
  have hpos : 0 < min (t / 2) ((T - t) / 2) := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
  have h1 : ε < t / 2 := hε.2.trans_le (min_le_left _ _)
  have h2 : ε < (T - t) / 2 := hε.2.trans_le (min_le_right _ _)
  unfold cutoff ramp
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos, sub_zero]
  · rw [div_nonpos_iff]; right; exact ⟨by linarith, hε.1.le⟩
  · rw [le_div_iff₀ hε.1]; linarith

end Cutoff

section Window

variable {d : ℕ} {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}

theorem measurable_slice (Φ : C1PeriodicTest d) (t : ℝ) :
    Measurable (fun x : UnitAddTorus (Fin d) => Φ.toCylinder (t, x)) :=
  Φ.contDiff.continuous.measurable.comp (measurable_const.prodMk (torusSection_measurable d))

/-- Pointwise comparison of the slice pairing with the face pairing. -/
theorem slice_pairing_le (Φ : C1PeriodicTest d) {t t0 Mφ η : ℝ}
    (hM : ∀ x, |Φ.toCylinder (t, x)| ≤ Mφ) (hM0 : ∀ x, |Φ.toCylinder (t0, x)| ≤ Mφ)
    (hη : ∀ x, |Φ.toCylinder (t, x) - Φ.toCylinder (t0, x)| ≤ η)
    {w f : UnitAddTorus (Fin d) → ℝ} (hw : Integrable w (torusMeasure d))
    (hf : Integrable f (torusMeasure d)) :
    |(∫ x, w x * Φ.toCylinder (t, x) ∂torusMeasure d) -
        ∫ x, f x * Φ.toCylinder (t0, x) ∂torusMeasure d| ≤
      Mφ * (∫ x, |w x - f x| ∂torusMeasure d) + η * ∫ x, |f x| ∂torusMeasure d := by
  have hb (t' : ℝ) (h : ∀ x, |Φ.toCylinder (t', x)| ≤ Mφ) (g : UnitAddTorus (Fin d) → ℝ)
      (hg : Integrable g (torusMeasure d)) :
      Integrable (fun x => g x * Φ.toCylinder (t', x)) (torusMeasure d) :=
    hg.mul_bdd (measurable_slice Φ t').aestronglyMeasurable (c := Mφ)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)
  have hwf : Integrable (fun x => w x - f x) (torusMeasure d) := hw.sub hf
  have h1 : Integrable (fun x => (w x - f x) * Φ.toCylinder (t, x)) (torusMeasure d) :=
    hb t hM _ hwf
  have h2 : Integrable (fun x => f x * (Φ.toCylinder (t, x) - Φ.toCylinder (t0, x)))
      (torusMeasure d) := by
    refine hf.mul_bdd (((measurable_slice Φ t).sub (measurable_slice Φ t0)).aestronglyMeasurable)
      (c := η) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]; exact hη x
  have hsplit : (∫ x, w x * Φ.toCylinder (t, x) ∂torusMeasure d) -
      ∫ x, f x * Φ.toCylinder (t0, x) ∂torusMeasure d =
      (∫ x, (w x - f x) * Φ.toCylinder (t, x) ∂torusMeasure d) +
        ∫ x, f x * (Φ.toCylinder (t, x) - Φ.toCylinder (t0, x)) ∂torusMeasure d := by
    have hf0 := hb t0 hM0 f hf
    rw [← integral_sub (hb t hM w hw) hf0, ← integral_add h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  have b1 : |∫ x, (w x - f x) * Φ.toCylinder (t, x) ∂torusMeasure d| ≤
      Mφ * ∫ x, |w x - f x| ∂torusMeasure d := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hwf.abs.const_mul Mφ) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)
  have b2 : |∫ x, f x * (Φ.toCylinder (t, x) - Φ.toCylinder (t0, x)) ∂torusMeasure d| ≤
      η * ∫ x, |f x| ∂torusMeasure d := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hf.abs.const_mul η) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hη x) (abs_nonneg _)
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add b1 b2)

end Window

section Window2

variable {d : ℕ} {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}

/-- **Layer averages of the slice pairing.** If the averages of `‖u(t,·) - f‖₁` over the layers `J
r`
tend to `0`, so do the averages of `|∫ u(t,·) Φ(t,·) - ∫ f Φ(t₀,·)|` over thinner layers. -/
theorem window_tendsto (hT : 0 < T) (hu : Integrable u (cylinderMeasure d T))
    (Φ : C1PeriodicTest d) {t0 Mφ : ℝ} (ht0 : t0 ∈ Icc 0 T)
    (hM : ∀ t ∈ Icc 0 T, ∀ x, |Φ.toCylinder (t, x)| ≤ Mφ) (hM0 : 0 ≤ Mφ)
    {f : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f (torusMeasure d))
    (J : ℝ → Set ℝ) (hJm : ∀ r, MeasurableSet (J r))
    (hJsub : ∀ r, 0 < r → r < T → J r ⊆ Ioo 0 T) (hJt0 : ∀ r, 0 < r → ∀ t ∈ J r, |t - t0| < r)
    (hJvol : ∀ r, 0 < r → r < T → volume.real (J r) = r)
    (havg : Tendsto (fun r => r⁻¹ * ∫ t in J r, ∫ x, |u (t, x) - f x| ∂torusMeasure d)
      (𝓝[>] 0) (𝓝 0))
    (c : ℝ → ℝ) (hc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Icc (c ε) (c ε + ε) ⊆ J (3 * ε)) :
    Tendsto (fun ε => ε⁻¹ * ∫ t in Icc (c ε) (c ε + ε),
      |(∫ x, u (t, x) * Φ.toCylinder (t, x) ∂torusMeasure d) -
        ∫ x, f x * Φ.toCylinder (t0, x) ∂torusMeasure d|) (𝓝[>] 0) (𝓝 0) := by
  set Γ : ℝ → ℝ := fun t => ∫ x, u (t, x) * Φ.toCylinder (t, x) ∂torusMeasure d with hΓ
  set A : ℝ := ∫ x, f x * Φ.toCylinder (t0, x) ∂torusMeasure d with hA
  set g : ℝ → ℝ := fun t => ∫ x, |u (t, x) - f x| ∂torusMeasure d with hg
  set F1 : ℝ := ∫ x, |f x| ∂torusMeasure d with hF1
  have hF1 : 0 ≤ F1 := integral_nonneg fun x => abs_nonneg _
  have hu' : Integrable u ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := hu
  have hsec : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      Integrable (fun x => u (t, x)) (torusMeasure d) := hu'.prod_right_ae
  have hΓint : Integrable Γ (volume.restrict (Ioo 0 T)) := by
    have h := integrable_mul_test hu (Φ.toCylinder_memLp_top T)
    have h' : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => u z * Φ.toCylinder z)
        ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := h
    exact h'.integral_prod_left
  have hgint : Integrable g (volume.restrict (Ioo 0 T)) := by
    have h : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => |u z - f z.2|)
        ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) :=
      (hu'.sub (hf.comp_snd _)).abs
    exact h.integral_prod_left
  have hAint : Integrable (fun t => |Γ t - A|) (volume.restrict (Ioo 0 T)) :=
    (hΓint.sub (integrable_const A)).abs
  have h3 : Tendsto (fun ε : ℝ => 3 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h0.const_mul (3 : ℝ)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := hε
      exact mul_pos three_pos hε'
  rw [Metric.tendsto_nhds]
  intro θ hθ
  have hηpos : 0 < θ / (6 * (F1 + 1)) := by positivity
  obtain ⟨δ, hδ, hmod⟩ := test_modulus Φ ht0 hηpos
  have hav : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (3 * ε)⁻¹ * (∫ t in J (3 * ε), g t) < θ / (6 * (Mφ + 1)) :=
    (havg.comp h3).eventually (gt_mem_nhds (by positivity))
  have hrange : min (δ / 3) (T / 3) > 0 := lt_min (by linarith) (by linarith)
  filter_upwards [hav, hc, Ioo_mem_nhdsGT hrange, self_mem_nhdsWithin] with ε hεav hεc hεr hεpos
  have hεpos : 0 < ε := hεpos
  have hε1 : ε < δ / 3 := hεr.2.trans_le (min_le_left _ _)
  have hε2 : ε < T / 3 := hεr.2.trans_le (min_le_right _ _)
  have hr3 : 3 * ε < T := by linarith
  have hJε := hJsub (3 * ε) (by linarith) hr3
  have hJfin : volume (J (3 * ε)) ≠ ∞ :=
    measure_ne_top_of_subset hJε (by simp [Real.volume_Ioo])
  have hpt : ∀ᵐ t ∂(volume.restrict (J (3 * ε))),
      |Γ t - A| ≤ Mφ * g t + θ / (6 * (F1 + 1)) * F1 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hJε hsec,
      ae_restrict_mem (hJm (3 * ε))] with t hts htJ
    have htI := hJε htJ
    have htIcc : t ∈ Icc 0 T := ⟨htI.1.le, htI.2.le⟩
    have hdist : |t - t0| < δ := (hJt0 (3 * ε) (by linarith) t htJ).trans (by linarith)
    exact slice_pairing_le Φ (hM t htIcc) (hM t0 ht0) (hmod t htIcc hdist) hts hf
  have hgJ : IntegrableOn g (J (3 * ε)) := IntegrableOn.mono_set hgint hJε
  have hconst : IntegrableOn (fun _ : ℝ => θ / (6 * (F1 + 1)) * F1) (J (3 * ε)) :=
    integrableOn_const hJfin
  have hI1 : ∫ t in Icc (c ε) (c ε + ε), |Γ t - A| ≤ ∫ t in J (3 * ε), |Γ t - A| :=
    setIntegral_mono_set (IntegrableOn.mono_set hAint hJε)
      (Eventually.of_forall fun t => abs_nonneg _) (hεc.eventuallyLE)
  have hI2 : ∫ t in J (3 * ε), |Γ t - A| ≤
      ∫ t in J (3 * ε), (Mφ * g t + θ / (6 * (F1 + 1)) * F1) :=
    setIntegral_mono_ae_restrict (IntegrableOn.mono_set hAint hJε)
      ((hgJ.const_mul Mφ).add hconst) hpt
  rw [integral_add (hgJ.const_mul Mφ) hconst, integral_const_mul, setIntegral_const,
    hJvol (3 * ε) (by linarith) hr3, smul_eq_mul] at hI2
  have hnn : 0 ≤ ε⁻¹ * ∫ t in Icc (c ε) (c ε + ε), |Γ t - A| :=
    mul_nonneg (inv_nonneg.mpr hεpos.le) (integral_nonneg fun t => abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hεinv : ε⁻¹ * (3 * ε) = 3 := by field_simp
  have key : ε⁻¹ * ∫ t in Icc (c ε) (c ε + ε), |Γ t - A| ≤
      3 * Mφ * ((3 * ε)⁻¹ * ∫ t in J (3 * ε), g t) + 3 * (θ / (6 * (F1 + 1)) * F1) := by
    have := mul_le_mul_of_nonneg_left (hI1.trans hI2) (inv_nonneg.mpr hεpos.le)
    refine this.trans (le_of_eq ?_)
    field_simp
  have b1 : 3 * Mφ * ((3 * ε)⁻¹ * ∫ t in J (3 * ε), g t) ≤ θ / 2 := by
    have h1 : 3 * Mφ * ((3 * ε)⁻¹ * ∫ t in J (3 * ε), g t) ≤
        3 * Mφ * (θ / (6 * (Mφ + 1))) :=
      mul_le_mul_of_nonneg_left hεav.le (by positivity)
    have h2 : 3 * Mφ * (θ / (6 * (Mφ + 1))) ≤ θ / 2 := by
      rw [show 3 * Mφ * (θ / (6 * (Mφ + 1))) = θ / 2 * (Mφ / (Mφ + 1)) by field_simp; ring]
      have : Mφ / (Mφ + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith [this, hθ]
    exact h1.trans h2
  have b2 : 3 * (θ / (6 * (F1 + 1)) * F1) < θ / 2 := by
    rw [show 3 * (θ / (6 * (F1 + 1)) * F1) = θ / 2 * (F1 / (F1 + 1)) by field_simp; ring]
    have : F1 / (F1 + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith [this, hθ]
  linarith

end Window2

section Green

variable {d : ℕ} {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}
  {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

theorem measurable_toCylinder (φ : C1PeriodicTest d) : Measurable φ.toCylinder :=
  φ.contDiff.continuous.measurable.comp (cylinderSection_measurable d)

theorem integrable_slice_pairing (hu : Integrable u (cylinderMeasure d T))
    (φ : C1PeriodicTest d) :
    Integrable (fun t => ∫ x, u (t, x) * φ.toCylinder (t, x) ∂torusMeasure d)
      (volume.restrict (Ioo 0 T)) := by
  have h := integrable_mul_test hu (φ.toCylinder_memLp_top T)
  have h' : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => u z * φ.toCylinder z)
      ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := h
  exact h'.integral_prod_left

theorem integrable_weight (hu : Integrable u (cylinderMeasure d T)) (φ : C1PeriodicTest d)
    {ω : ℝ → ℝ} (hωc : Continuous ω) {W : ℝ} (hW : ∀ t, |ω t| ≤ W) :
    Integrable (fun z => u z * (ω z.1 * φ.toCylinder z)) (cylinderMeasure d T) := by
  obtain ⟨M, hM0, hM⟩ := test_bound φ T
  have hae : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  refine hu.mul_bdd (((hωc.measurable.comp measurable_fst).mul
    (measurable_toCylinder φ)).aestronglyMeasurable) (c := W * M) ?_
  filter_upwards [hae] with z hz
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hW _) (hM z.1 ⟨hz.1.le, hz.2.le⟩ z.2) (abs_nonneg _)
    ((abs_nonneg _).trans (hW 0))

theorem integrable_weight_slice (hu : Integrable u (cylinderMeasure d T)) (φ : C1PeriodicTest d)
    {ω : ℝ → ℝ} (hωc : Continuous ω) {W : ℝ} (hW : ∀ t, |ω t| ≤ W) :
    Integrable (fun t => ω t * ∫ x, u (t, x) * φ.toCylinder (t, x) ∂torusMeasure d)
      (volume.restrict (Ioo 0 T)) :=
  (integrable_slice_pairing hu φ).bdd_mul (c := W) hωc.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hW t)

/-- Weighting a slice pairing by a function of time. -/
theorem integral_weight_eq (hu : Integrable u (cylinderMeasure d T)) (φ : C1PeriodicTest d)
    {ω : ℝ → ℝ} (hωc : Continuous ω) {W : ℝ} (hW : ∀ t, |ω t| ≤ W) :
    (∫ z, u z * (ω z.1 * φ.toCylinder z) ∂cylinderMeasure d T) =
      ∫ t in Ioo 0 T, ω t * ∫ x, u (t, x) * φ.toCylinder (t, x) ∂torusMeasure d := by
  rw [cylinder_fubini (integrable_weight hu φ hωc hW)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  ring

theorem abs_weight_le {ε K : ℝ} (hε : 0 < ε) (hK : ∀ r, stepDeriv r ≤ K) (c t : ℝ) :
    |ε⁻¹ * stepDeriv ((t - c) / ε)| ≤ ε⁻¹ * K := by
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hε.le) (stepDeriv_nonneg _))]
  exact mul_le_mul_of_nonneg_left (hK _) (inv_nonneg.mpr hε.le)

theorem continuous_weight (ε c : ℝ) : Continuous (fun t : ℝ => ε⁻¹ * stepDeriv ((t - c) / ε)) :=
  continuous_const.mul
    (continuous_stepDeriv.comp ((continuous_id.sub continuous_const).div_const ε))

/-- **The Green formula in time.** For any averaged `L¹` traces `a`, `b` of `u`, every periodic `C¹`
test function satisfies the full time Green formula, with no condition at the time faces. -/
theorem time_green (hT : 0 < T) (hu : Integrable u (cylinderMeasure d T))
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    (htime : TimeIdentity d T u τ) {a b : UnitAddTorus (Fin d) → ℝ}
    (htr : HasTimeTraces T u a b) (φ : C1PeriodicTest d) :
    τ.Integrable φ.toCylinder ∧
      Integrable (fun z => u z * φ.timeDeriv z) (cylinderMeasure d T) ∧
      Integrable (fun x => b x * φ.toCylinder (T, x)) (torusMeasure d) ∧
      Integrable (fun x => a x * φ.toCylinder (0, x)) (torusMeasure d) ∧
      (∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T) + (∫ᵛ z, φ.toCylinder z ∂•τ) =
        (∫ x, b x * φ.toCylinder (T, x) ∂torusMeasure d) -
          ∫ x, a x * φ.toCylinder (0, x) ∂torusMeasure d := by
  obtain ⟨-, -, ha, hb, hatr, hbtr⟩ := htr
  obtain ⟨M, hM0, hM⟩ := test_bound φ T
  obtain ⟨C', hC'⟩ := exists_ae_bound_of_memLp_top (φ.timeDeriv_memLp_top T)
  obtain ⟨K, hK⟩ := exists_bound_stepDeriv
  have hcyl : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hvar : ∀ᵐ z ∂τ.variation, z ∈ Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
    mem_ae_iff.mpr hτ
  have hΦτ : τ.Integrable φ.toCylinder := by
    refine integrable_of_bounded_signed τ (measurable_toCylinder φ).aestronglyMeasurable
      (M := M) ?_
    filter_upwards [hvar] with z hz
    rw [Real.norm_eq_abs]
    exact hM z.1 ⟨hz.1.1.le, hz.1.2.le⟩ z.2
  have hΦt : Integrable (fun z => u z * φ.timeDeriv z) (cylinderMeasure d T) :=
    integrable_mul_test hu (φ.timeDeriv_memLp_top T)
  have hbΦ : Integrable (fun x => b x * φ.toCylinder (T, x)) (torusMeasure d) :=
    hb.mul_bdd (measurable_slice φ T).aestronglyMeasurable (c := M)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hM T ⟨hT.le, le_rfl⟩ x)
  have haΦ : Integrable (fun x => a x * φ.toCylinder (0, x)) (torusMeasure d) :=
    ha.mul_bdd (measurable_slice φ 0).aestronglyMeasurable (c := M)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hM 0 ⟨le_rfl, hT.le⟩ x)
  refine ⟨hΦτ, hΦt, hbΦ, haΦ, ?_⟩
  set A0 : ℝ := ∫ x, a x * φ.toCylinder (0, x) ∂torusMeasure d with hA0
  set B0 : ℝ := ∫ x, b x * φ.toCylinder (T, x) ∂torusMeasure d with hB0
  -- weights
  have hderiv_bound : ∀ ε : ℝ, 0 < ε → ∀ t, |deriv (cutoff T ε) t| ≤ 2 * (ε⁻¹ * K) := by
    intro ε hε t
    rw [deriv_cutoff]
    have h1 := abs_weight_le hε hK ε t
    have h2 := abs_weight_le hε hK (T - 2 * ε) t
    have := abs_sub (ε⁻¹ * stepDeriv ((t - ε) / ε)) (ε⁻¹ * stepDeriv ((t - (T - 2 * ε)) / ε))
    linarith
  have hI1 : ∀ ε : ℝ, 0 < ε →
      Integrable (fun z => u z * (deriv (cutoff T ε) z.1 * φ.toCylinder z))
        (cylinderMeasure d T) := fun ε hε =>
    integrable_weight hu φ ((contDiff_cutoff T ε).continuous_deriv le_rfl) (hderiv_bound ε hε)
  have hI2 : ∀ ε : ℝ, Integrable (fun z => u z * (cutoff T ε z.1 * φ.timeDeriv z))
        (cylinderMeasure d T) := fun ε => by
    refine hu.mul_bdd (c := C') (((contDiff_cutoff T ε).continuous.measurable.comp
      measurable_fst).aestronglyMeasurable.mul (φ.timeDeriv_memLp_top T).aestronglyMeasurable) ?_
    filter_upwards [hC'] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    have := abs_cutoff_le T ε z.1
    rw [Real.norm_eq_abs] at hz
    calc |cutoff T ε z.1| * |φ.timeDeriv z| ≤ 1 * C' :=
          mul_le_mul this hz (abs_nonneg _) zero_le_one
      _ = C' := one_mul C'
  -- the cutoff identity
  have hid : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ᵛ z, cutoff T ε z.1 * φ.toCylinder z ∂•τ) =
        -((∫ z, u z * (deriv (cutoff T ε) z.1 * φ.toCylinder z) ∂cylinderMeasure d T) +
          ∫ z, u z * (cutoff T ε z.1 * φ.timeDeriv z) ∂cylinderMeasure d T) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < T / 2 by linarith)] with ε hε
    have hint : (cutTest φ (cutoff T ε) (contDiff_cutoff T ε)).InteriorTime T :=
      ⟨fun x => by
        change cutoff T ε 0 * φ (0, x) = 0
        rw [cutoff_zero hε.1 (by linarith [hε.2]), zero_mul],
       fun x => by
        change cutoff T ε T * φ (T, x) = 0
        rw [cutoff_top hε.1 (by linarith [hε.2]), zero_mul]⟩
    have h := (htime _ hint).2.2
    simp only [cutTest_toCylinder, cutTest_timeDeriv] at h
    rw [h]
    congr 1
    rw [← integral_add (hI1 ε hε.1) (hI2 ε)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    ring
  -- limit of the measure term
  have hL1 : Tendsto (fun ε => ∫ᵛ z, cutoff T ε z.1 * φ.toCylinder z ∂•τ) (𝓝[>] 0)
      (𝓝 (∫ᵛ z, φ.toCylinder z ∂•τ)) := by
    refine VectorMeasure.tendsto_integral_filter_of_dominated_convergence
      (B := ContinuousLinearMap.lsmul ℝ ℝ) (fun _ => M) ?_ ?_ (integrable_const M) ?_
    · exact Eventually.of_forall fun ε => (((contDiff_cutoff T ε).continuous.measurable.comp
        measurable_fst).mul (measurable_toCylinder φ)).aestronglyMeasurable
    · refine Eventually.of_forall fun ε => ?_
      filter_upwards [hvar] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      calc |cutoff T ε z.1| * |φ.toCylinder z| ≤ 1 * M :=
            mul_le_mul (abs_cutoff_le T ε z.1) (hM z.1 ⟨hz.1.1.le, hz.1.2.le⟩ z.2)
              (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    · filter_upwards [hvar] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_cutoff_eq_one hz.1] with ε hε
      rw [hε, one_mul]
  -- limit of the interior term
  have hL2 : Tendsto (fun ε => ∫ z, u z * (cutoff T ε z.1 * φ.timeDeriv z) ∂cylinderMeasure d T)
      (𝓝[>] 0) (𝓝 (∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => |u z| * C') ?_ ?_
      (hu.abs.mul_const C') ?_
    · exact Eventually.of_forall fun ε => hu.aestronglyMeasurable.mul
        (((contDiff_cutoff T ε).continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
          (φ.timeDeriv_memLp_top T).aestronglyMeasurable)
    · refine Eventually.of_forall fun ε => ?_
      filter_upwards [hC'] with z hz
      rw [Real.norm_eq_abs] at hz
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := abs_cutoff_le T ε z.1
      calc |u z| * (|cutoff T ε z.1| * |φ.timeDeriv z|) ≤ |u z| * (1 * C') :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 hz (abs_nonneg _) zero_le_one)
              (abs_nonneg _)
        _ = |u z| * C' := by rw [one_mul]
    · filter_upwards [hcyl] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_cutoff_eq_one hz] with ε hε
      rw [hε, one_mul]
  -- limit of the layer term
  have hΓint := integrable_slice_pairing hu φ
  have hL3 : Tendsto (fun ε => ∫ z, u z * (deriv (cutoff T ε) z.1 * φ.toCylinder z)
      ∂cylinderMeasure d T) (𝓝[>] 0) (𝓝 (A0 - B0)) := by
    have hl := layer_tendsto (T := T) stepDeriv continuous_stepDeriv stepDeriv_nonneg hK
      (fun r hr => stepDeriv_eq_zero hr) integral_stepDeriv
      (fun t => ∫ x, u (t, x) * φ.toCylinder (t, x) ∂torusMeasure d) A0 hΓint (fun ε => ε)
      (by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < T / 3 by linarith)] with ε hε x hx
        exact ⟨by linarith [hε.1, hx.1], by linarith [hε.2, hx.2]⟩)
      (window_tendsto hT hu φ (t0 := 0) ⟨le_rfl, hT.le⟩ hM hM0 ha (fun r => Ioo 0 r)
        (fun r => measurableSet_Ioo) (fun r hr hrT => Ioo_subset_Ioo le_rfl hrT.le)
        (fun r hr t ht => by rw [sub_zero, abs_of_pos ht.1]; exact ht.2)
        (fun r hr _ => by simp [measureReal_def, Real.volume_Ioo, hr.le]) hatr (fun ε => ε)
        (by
          filter_upwards [self_mem_nhdsWithin] with ε hε x hx
          have hε' : 0 < ε := hε
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    have hr := layer_tendsto (T := T) stepDeriv continuous_stepDeriv stepDeriv_nonneg hK
      (fun r hr => stepDeriv_eq_zero hr) integral_stepDeriv
      (fun t => ∫ x, u (t, x) * φ.toCylinder (t, x) ∂torusMeasure d) B0 hΓint
      (fun ε => T - 2 * ε)
      (by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < T / 3 by linarith)] with ε hε x hx
        exact ⟨by linarith [hε.2, hx.1], by linarith [hε.1, hx.2]⟩)
      (window_tendsto hT hu φ (t0 := T) ⟨hT.le, le_rfl⟩ hM hM0 hb (fun r => Ioo (T - r) T)
        (fun r => measurableSet_Ioo)
        (fun r hr hrT t ht => ⟨by linarith [ht.1], ht.2⟩)
        (fun r hr t ht => by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.1])
        (fun r hr _ => by simp [measureReal_def, Real.volume_Ioo, hr.le]) hbtr
        (fun ε => T - 2 * ε)
        (by
          filter_upwards [self_mem_nhdsWithin] with ε hε x hx
          have hε' : 0 < ε := hε
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    refine Tendsto.congr' ?_ (hl.sub hr)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < T / 3 by linarith)] with ε hε
    have hε0 : 0 < ε := hε.1
    rw [integral_weight_eq hu φ ((contDiff_cutoff T ε).continuous_deriv le_rfl)
      (hderiv_bound ε hε0)]
    have hA := integrable_weight_slice hu φ (continuous_weight ε ε) (abs_weight_le hε0 hK ε)
    have hC := integrable_weight_slice hu φ (continuous_weight ε (T - 2 * ε))
      (abs_weight_le hε0 hK (T - 2 * ε))
    rw [← integral_sub hA hC]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    simp only [deriv_cutoff]
    ring
  have hsum := (hL3.add hL2).neg
  have heq := tendsto_nhds_unique (Tendsto.congr' hid hL1) hsum
  linarith

end Green

section Unique

variable {d : ℕ} {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}

/-- Averaged `L¹` limits of the sections towards one end of the time interval are unique. -/
theorem trace_unique_aux (hu : Integrable u (cylinderMeasure d T))
    {f f' : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f (torusMeasure d))
    (hf' : Integrable f' (torusMeasure d)) (J : ℝ → Set ℝ) (hJm : ∀ r, MeasurableSet (J r))
    (hJsub : ∀ r, 0 < r → r < T → J r ⊆ Ioo 0 T)
    (hJvol : ∀ r, 0 < r → r < T → volume.real (J r) = r)
    (hav : Tendsto (fun r => r⁻¹ * ∫ t in J r, ∫ x, |u (t, x) - f x| ∂torusMeasure d)
      (𝓝[>] 0) (𝓝 0))
    (hav' : Tendsto (fun r => r⁻¹ * ∫ t in J r, ∫ x, |u (t, x) - f' x| ∂torusMeasure d)
      (𝓝[>] 0) (𝓝 0)) (hT : 0 < T) :
    f =ᵐ[torusMeasure d] f' := by
  have hu' : Integrable u ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := hu
  have hsec : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      Integrable (fun x => u (t, x)) (torusMeasure d) := hu'.prod_right_ae
  have hgint : ∀ c : UnitAddTorus (Fin d) → ℝ, Integrable c (torusMeasure d) →
      Integrable (fun t => ∫ x, |u (t, x) - c x| ∂torusMeasure d) (volume.restrict (Ioo 0 T)) := by
    intro c hc
    have h : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => |u z - c z.2|)
        ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) :=
      (hu'.sub (hc.comp_snd _)).abs
    exact h.integral_prod_left
  set X : ℝ := ∫ x, |f x - f' x| ∂torusMeasure d with hX
  have hX0 : 0 ≤ X := integral_nonneg fun x => abs_nonneg _
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ), X ≤
      r⁻¹ * (∫ t in J r, ∫ x, |u (t, x) - f x| ∂torusMeasure d) +
        r⁻¹ * ∫ t in J r, ∫ x, |u (t, x) - f' x| ∂torusMeasure d := by
    filter_upwards [Ioo_mem_nhdsGT hT] with r hr
    have hJ := hJsub r hr.1 hr.2
    have hpt : ∀ᵐ t ∂(volume.restrict (J r)), X ≤
        (∫ x, |u (t, x) - f x| ∂torusMeasure d) + ∫ x, |u (t, x) - f' x| ∂torusMeasure d := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hJ hsec] with t hts
      have h1 : Integrable (fun x => |u (t, x) - f x|) (torusMeasure d) := (hts.sub hf).abs
      have h2 : Integrable (fun x => |u (t, x) - f' x|) (torusMeasure d) := (hts.sub hf').abs
      rw [← integral_add h1 h2]
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) (h1.add h2)
        (Eventually.of_forall fun x => ?_)
      have := abs_sub (u (t, x) - f' x) (u (t, x) - f x)
      have e : u (t, x) - f' x - (u (t, x) - f x) = f x - f' x := by ring
      rw [e] at this
      show |f x - f' x| ≤ |u (t, x) - f x| + |u (t, x) - f' x|
      rw [add_comm]
      exact this
    have hfin : volume (J r) ≠ ∞ := measure_ne_top_of_subset hJ (by simp [Real.volume_Ioo])
    have hsumI : IntegrableOn (fun t => (∫ x, |u (t, x) - f x| ∂torusMeasure d) +
        ∫ x, |u (t, x) - f' x| ∂torusMeasure d) (J r) :=
      (IntegrableOn.mono_set (hgint f hf) hJ).add (IntegrableOn.mono_set (hgint f' hf') hJ)
    have hI := setIntegral_mono_ae_restrict (integrableOn_const hfin) hsumI hpt
    rw [setIntegral_const, hJvol r hr.1 hr.2, smul_eq_mul,
      integral_add (IntegrableOn.mono_set (hgint f hf) hJ)
        (IntegrableOn.mono_set (hgint f' hf') hJ)] at hI
    rw [← mul_add]
    rw [inv_mul_eq_div, le_div_iff₀ hr.1, mul_comm]
    exact hI
  have hle : X ≤ 0 + 0 := ge_of_tendsto (hav.add hav') hbound
  have hX00 : X = 0 := le_antisymm (by linarith) hX0
  have hzero : (fun x => |f x - f' x|) =ᵐ[torusMeasure d] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg _) (hf.sub hf').abs).mp hX00
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

/-- The two averaged `L¹` traces of `HasTimeTraces` are unique almost everywhere. -/
theorem hasTimeTraces_unique {a b a' b' : UnitAddTorus (Fin d) → ℝ}
    (h : HasTimeTraces T u a b) (h' : HasTimeTraces T u a' b') :
    a =ᵐ[torusMeasure d] a' ∧ b =ᵐ[torusMeasure d] b' := by
  obtain ⟨hT, hu, ha, hb, hal, hbl⟩ := h
  obtain ⟨-, -, ha', hb', hal', hbl'⟩ := h'
  refine ⟨trace_unique_aux hu ha ha' (fun r => Ioo 0 r) (fun r => measurableSet_Ioo)
    (fun r hr hrT => Ioo_subset_Ioo le_rfl hrT.le)
    (fun r hr _ => by simp [measureReal_def, Real.volume_Ioo, hr.le]) hal hal' hT,
    trace_unique_aux hu hb hb' (fun r => Ioo (T - r) T) (fun r => measurableSet_Ioo)
    (fun r hr hrT => Ioo_subset_Ioo (by linarith) le_rfl)
    (fun r hr _ => by simp [measureReal_def, Real.volume_Ioo, hr.le]) hbl hbl' hT⟩

end Unique

/-- **Time traces and the Green formula for BV with a measure time derivative.** If `u` has the
anisotropic BV structure on `(0,T) × 𝕋ᵈ`, then `u` has averaged `L¹` time traces `a`, `b` at the two
faces, bounded in `L¹` by the mass of `u` and of `τ`, and every periodic `C¹` test function, with
no condition at the faces, satisfies `∫ u ∂ₜφ + ∫ φ dτ = ∫ b φ(T) - ∫ a φ(0)`. -/
theorem bv_time_trace_green {d : ℕ} {T : ℝ} (u : ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d)))
    (hBV : HasAnisotropicBV T u g τ) :
    ∃ a b : UnitAddTorus (Fin d) → ℝ, HasTimeTraces T u a b ∧
      (∫ x, |a x| ∂torusMeasure d) + (∫ x, |b x| ∂torusMeasure d) ≤
        (2 / T) * (∫ z, |u z| ∂cylinderMeasure d T) + 2 * (τ.variation univ).toReal ∧
      ∀ φ : C1PeriodicTest d,
        τ.Integrable φ.toCylinder ∧
        Integrable (fun z => u z * φ.timeDeriv z) (cylinderMeasure d T) ∧
        Integrable (fun x => b x * φ.toCylinder (T, x)) (torusMeasure d) ∧
        Integrable (fun x => a x * φ.toCylinder (0, x)) (torusMeasure d) ∧
        (∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T) + (∫ᵛ z, φ.toCylinder z ∂•τ) =
          (∫ x, b x * φ.toCylinder (T, x) ∂torusMeasure d) -
            ∫ x, a x * φ.toCylinder (0, x) ∂torusMeasure d := by
  obtain ⟨hT, hu, -, hτ, htime, -⟩ := hBV
  obtain ⟨a, b, htr, hbound⟩ := exists_time_traces hT hu hτ htime
  exact ⟨a, b, htr, hbound, fun φ => time_green hT hu hτ htime htr φ⟩

end

end AnalysisBase.BoundedVariation
