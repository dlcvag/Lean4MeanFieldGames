/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.CoareaScalarIntegration

/-!
# Polar coordinates with the Hausdorff measure of spheres

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 3.12 (printed p. 140): for `g` summable on `ℝⁿ`, `∫ g dx = ∫_0^∞ (∫_{∂B(r)} g dH^{n-1}) dr`
and `d/dr ∫_{B(r)} g dx = ∫_{∂B(r)} g dH^{n-1}` for a.e. `r > 0`.

As in the book, the formula is Theorem 3.11 (here in its scalar form
`integrable_and_integral_mul_norm_fderiv_eq`) for `f(x) = |x|`, which is `1`-Lipschitz with
`|Df| = 1` away from the origin, and `{f = r} = ∂B(r)`. The derivative statement follows from the
formula for `g 1_{B(s)}` and the Lebesgue differentiation theorem.
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set Metric
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- At `x ≠ 0` the norm has derivative of norm `1`. -/
theorem norm_fderiv_norm_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖fderiv ℝ (fun y : E => ‖y‖) x‖ = 1 := by
  have hd : DifferentiableAt ℝ (fun y : E => ‖y‖) x :=
    DifferentiableAt.norm ℝ (differentiableAt_id (𝕜 := ℝ) (x := x)) hx
  apply le_antisymm
  · simpa using norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x)
      (show LipschitzWith 1 (fun y : E => ‖y‖) from lipschitzWith_one_norm)
  set L := fderiv ℝ (fun y : E => ‖y‖) x with hL
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hγ : HasDerivAt (fun s : ℝ => s • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hdx : HasFDerivAt (fun y : E => ‖y‖) L ((1 : ℝ) • x) := by
    rw [one_smul]; exact hd.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => ‖s • x‖) (L x) 1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s • x) (1 : ℝ) hdx hγ
  have hlin : HasDerivAt (fun s : ℝ => ‖s • x‖) ‖x‖ 1 := by
    have : HasDerivAt (fun s : ℝ => s * ‖x‖) ‖x‖ 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const ‖x‖
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs)]
  have h1 : L x = ‖x‖ := hcomp.unique hlin
  have h2 : ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
  rw [h1, Real.norm_of_nonneg hxpos.le] at h2
  nlinarith

/-- The slice `{|x| = s}` is the sphere of radius `s`. -/
theorem norm_preimage_singleton_eq_sphere {E : Type*} [NormedAddCommGroup E] (s : ℝ) :
    (fun x : E => ‖x‖) ⁻¹' {s} = sphere (0 : E) s := by
  ext x; simp

/-- The slice integral over the spheres vanishes off `(0, ∞)`, almost everywhere. -/
theorem ae_setIntegral_sphere_eq_zero {n : ℕ} [NeZero n] (g : 𝔼 n → ℝ) :
    ∀ᵐ s : ℝ, s ∈ (Ioi (0 : ℝ))ᶜ →
      ∫ x in sphere (0 : 𝔼 n) s, g x ∂(μHE[n - 1] : Measure (𝔼 n)) = 0 := by
  filter_upwards [(countable_singleton (0 : ℝ)).ae_notMem (μ := (volume : Measure ℝ))] with s hs hs0
  have hs' : s < 0 := lt_of_le_of_ne (not_lt.1 hs0) (fun h => hs (by simp [h]))
  rw [sphere_eq_empty_of_neg hs', Measure.restrict_empty, integral_zero_measure]

/-- **Polar coordinates** (Evans–Gariepy, Theorem 3.12, p. 140), in the book's form. -/
theorem integrable_and_integral_eq_integral_sphere_euclideanHausdorffMeasure {n : ℕ} [NeZero n]
    {g : 𝔼 n → ℝ} (hg : Integrable g volume) :
    (∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
        Integrable g ((μHE[n - 1] : Measure (𝔼 n)).restrict (Metric.sphere (0 : 𝔼 n) r))) ∧
      IntegrableOn (fun r : ℝ =>
        ∫ x in Metric.sphere (0 : 𝔼 n) r, g x ∂(μHE[n - 1] : Measure (𝔼 n))) (Ioi 0) volume ∧
      ∫ x, g x ∂volume =
        ∫ r in Ioi (0 : ℝ),
          (∫ x in Metric.sphere (0 : 𝔼 n) r, g x ∂(μHE[n - 1] : Measure (𝔼 n))) ∂volume := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have key := integrable_and_integral_mul_norm_fderiv_eq hn
    (f := fun x : 𝔼 n => ‖x‖) (K := 1) lipschitzWith_one_norm hg
  simp_rw [norm_preimage_singleton_eq_sphere] at key
  obtain ⟨k1, _, k3, k4⟩ := key
  have hne : ∀ᵐ x ∂(volume : Measure (𝔼 n)), ‖fderiv ℝ (fun y : 𝔼 n => ‖y‖) x‖ = 1 := by
    have : Nontrivial (𝔼 n) := by
      have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
      infer_instance
    filter_upwards [(countable_singleton (0 : 𝔼 n)).ae_notMem (μ := (volume : Measure (𝔼 n)))]
      with x hx
    exact norm_fderiv_norm_eq_one (fun h => hx (by simp [h]))
  refine ⟨ae_restrict_of_ae k1, k3.integrableOn, ?_⟩
  have h1 : ∫ x, g x * ‖fderiv ℝ (fun y : 𝔼 n => ‖y‖) x‖ ∂volume = ∫ x, g x ∂volume :=
    integral_congr_ae (hne.mono fun x hx => by simp [hx])
  have hz : ∫ s in (Ioi (0 : ℝ))ᶜ, ∫ x in sphere (0 : 𝔼 n) s, g x ∂(μHE[n - 1] : Measure (𝔼 n)) =
      0 := setIntegral_eq_zero_of_ae_eq_zero (ae_setIntegral_sphere_eq_zero (n := n) g)
  rw [← h1, k4, ← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) k3, hz, add_zero]

/-- **Radial derivative of ball integrals** (Evans–Gariepy, Theorem 3.12, p. 140). The ball
integral is `∫_0^s Φ` with `Φ(r) = ∫_{∂B(r)} g dH^{n-1}` by the formula applied to `g 1_{B(s)}`,
and the Lebesgue differentiation theorem applies to the summable function `Φ 1_{r>0}`. -/
theorem ae_hasDerivAt_integral_ball_eq_integral_sphere_euclideanHausdorffMeasure {n : ℕ}
    [NeZero n] {g : 𝔼 n → ℝ} (hg : Integrable g volume) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      HasDerivAt (fun s : ℝ => ∫ x in Metric.ball (0 : 𝔼 n) s, g x ∂volume)
        (∫ x in Metric.sphere (0 : 𝔼 n) r, g x ∂(μHE[n - 1] : Measure (𝔼 n))) r := by
  set μ : Measure (𝔼 n) := μHE[n - 1] with hμ
  set Φ : ℝ → ℝ := fun r => ∫ x in sphere (0 : 𝔼 n) r, g x ∂μ with hΦ
  obtain ⟨_, hΦi, _⟩ := integrable_and_integral_eq_integral_sphere_euclideanHausdorffMeasure hg
  have hΦ' : Integrable ((Ioi (0 : ℝ)).indicator Φ) volume :=
    (integrable_indicator_iff measurableSet_Ioi).2 hΦi
  have hform : ∀ s : ℝ, 0 < s →
      ∫ x in ball (0 : 𝔼 n) s, g x ∂volume = ∫ r in (0 : ℝ)..s, (Ioi (0 : ℝ)).indicator Φ r := by
    intro s hs
    have hgs : Integrable ((ball (0 : 𝔼 n) s).indicator g) volume := hg.indicator measurableSet_ball
    obtain ⟨_, _, h3⟩ := integrable_and_integral_eq_integral_sphere_euclideanHausdorffMeasure hgs
    have hslice : ∀ r : ℝ, ∫ x in sphere (0 : 𝔼 n) r, (ball (0 : 𝔼 n) s).indicator g x ∂μ =
        (Iio s).indicator Φ r := by
      intro r
      by_cases hr : r < s
      · rw [indicator_of_mem (show r ∈ Iio s from hr)]
        refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun x hx => ?_
        refine indicator_of_mem ?_ _
        rw [mem_ball_zero_iff]
        rw [mem_sphere_zero_iff_norm] at hx
        rw [hx]; exact hr
      · rw [indicator_of_notMem (show r ∉ Iio s from hr)]
        have : ∀ x ∈ sphere (0 : 𝔼 n) r, (ball (0 : 𝔼 n) s).indicator g x = 0 := by
          intro x hx
          refine indicator_of_notMem ?_ _
          rw [mem_ball_zero_iff]
          rw [mem_sphere_zero_iff_norm] at hx
          rw [hx]; exact hr
        rw [setIntegral_congr_fun Metric.isClosed_sphere.measurableSet this, integral_zero]
    rw [← integral_indicator measurableSet_ball, h3]
    refine (setIntegral_congr_fun measurableSet_Ioi (fun r _ => hslice r)).trans ?_
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
      intervalIntegral.integral_of_le hs.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    exact (indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr.1) Φ).symm
  filter_upwards [ae_restrict_of_ae
      (LocallyIntegrable.ae_hasDerivAt_integral hΦ'.locallyIntegrable),
    ae_restrict_mem measurableSet_Ioi] with r hr hpos
  have h0 := hr 0
  rw [indicator_of_mem hpos] at h0
  refine h0.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hpos] with s hs
  exact hform s hs

open scoped Pointwise

/-- `∫_0^1 t^{n-1} dt = 1/n`, in `[0, ∞]`. -/
theorem lintegral_Ioo_pow {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal t ^ (n - 1) = ENNReal.ofReal (1 / n) := by
  have h1 : ∀ t ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal t ^ (n - 1) = ENNReal.ofReal (t ^ (n - 1)) :=
    fun t ht => (ENNReal.ofReal_pow ht.1.le _).symm
  rw [setLIntegral_congr_fun measurableSet_Ioo h1,
    ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp
  · exact (continuous_pow _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => pow_nonneg ht.1.le _

/-- **`toSphere` is `H^{n-1}` on the unit sphere**, for Borel subsets of the sphere. The book's
route is followed: `Theorem 3.10` for `|x|` and the cone `{r u : 0 < r < 1, u ∈ S}`. -/
theorem toSphere_apply_eq_euclideanHausdorffMeasure {n : ℕ} [NeZero n]
    {S : Set (sphere (0 : 𝔼 n) 1)} (hS : MeasurableSet S) :
    (volume : Measure (𝔼 n)).toSphere S = (μHE[n - 1] : Measure (𝔼 n)) ((↑) '' S) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  set A : Set (𝔼 n) := ((↑) '' S : Set (𝔼 n)) with hA
  have hAm : MeasurableSet A := MeasurableSet.subtype_image Metric.isClosed_sphere.measurableSet hS
  have hAs : A ⊆ sphere (0 : 𝔼 n) 1 := by
    rintro _ ⟨u, -, rfl⟩; exact u.2
  set C : Set (𝔼 n) := Ioo (0 : ℝ) 1 • A with hC
  have hmem : ∀ x : 𝔼 n, x ∈ C ↔ 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ ‖x‖⁻¹ • x ∈ A := by
    intro x
    constructor
    · rintro ⟨r, hr, a, ha, rfl⟩
      have h1 : ‖a‖ = 1 := by simpa using hAs ha
      have h2 : ‖r • a‖ = r := by rw [norm_smul, h1, Real.norm_of_nonneg hr.1.le, mul_one]
      rw [h2]
      refine ⟨hr.1, hr.2, ?_⟩
      rwa [smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul]
    · rintro ⟨h0, h1, h2⟩
      exact ⟨‖x‖, ⟨h0, h1⟩, _, h2, by
        simp only [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]⟩
  have hCm : MeasurableSet C := by
    have : C = {x : 𝔼 n | 0 < ‖x‖ ∧ ‖x‖ < 1} ∩ (fun x : 𝔼 n => ‖x‖⁻¹ • x) ⁻¹' A := by
      ext x; simp only [hmem, mem_inter_iff, mem_ofPred_eq, mem_preimage]; tauto
    rw [this]
    refine MeasurableSet.inter ?_ ?_
    · exact (measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    · exact (measurable_norm.inv.smul measurable_id) hAm
  have h1 : (volume : Measure (𝔼 n)).toSphere S = n * volume C := by
    rw [Measure.toSphere_apply' (μ := (volume : Measure (𝔼 n))) hS, finrank_euclideanSpace_fin]
  have hslice : ∀ t : ℝ, C ∩ (fun x : 𝔼 n => ‖x‖) ⁻¹' {t} =
      if t ∈ Ioo (0 : ℝ) 1 then t • A else ∅ := by
    intro t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [ite_eq_left ht]
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, hmem]
      constructor
      · rintro ⟨⟨h0, h1, h2⟩, h3⟩
        rw [h3] at h2
        exact ⟨_, h2, by simp only [smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul]⟩
      · rintro ⟨a, ha, rfl⟩
        have h1 : ‖a‖ = 1 := by simpa using hAs ha
        have h2 : ‖t • a‖ = t := by rw [norm_smul, h1, Real.norm_of_nonneg ht.1.le, mul_one]
        refine ⟨⟨?_, ?_, ?_⟩, h2⟩
        · rw [h2]; exact ht.1
        · rw [h2]; exact ht.2
        · rwa [h2, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
    · rw [ite_eq_right ht]
      refine eq_empty_of_forall_notMem fun x hx => ht ?_
      obtain ⟨hxC, h3⟩ := hx
      obtain ⟨h0, h1, _⟩ := (hmem x).1 hxC
      have h3' : ‖x‖ = t := h3
      rw [← h3']; exact ⟨h0, h1⟩
  have hF : ∀ t : ℝ, (μHE[n - 1] : Measure (𝔼 n)) (C ∩ (fun x : 𝔼 n => ‖x‖) ⁻¹' {t}) =
      (Ioo (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal t ^ (n - 1) * μHE[n - 1] A) t := by
    intro t
    rw [hslice t]
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [ite_eq_left ht, indicator_of_mem ht,
        Measure.euclideanHausdorffMeasure_smul₀ (n - 1) ht.1.ne' A, ENNReal.smul_def,
        smul_eq_mul, ENNReal.coe_pow]
      congr 2
      rw [← Real.toNNReal_eq_nnnorm_of_nonneg ht.1.le]
      rfl
    · rw [ite_eq_right ht, indicator_of_notMem ht, measure_empty]
  have hc := lintegral_enorm_fderiv_eq_lintegral_slice (A := C) hn
    (f := fun x : 𝔼 n => ‖x‖) (K := 1) lipschitzWith_one_norm hCm.nullMeasurableSet
  have hL : ∫⁻ x in C, ‖fderiv ℝ (fun y : 𝔼 n => ‖y‖) x‖ₑ ∂volume = volume C := by
    have hne : ∀ᵐ x ∂(volume : Measure (𝔼 n)), ‖fderiv ℝ (fun y : 𝔼 n => ‖y‖) x‖ₑ = 1 := by
      have : Nontrivial (𝔼 n) := by
        have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
        infer_instance
      filter_upwards [(countable_singleton (0 : 𝔼 n)).ae_notMem (μ := (volume : Measure (𝔼 n)))]
        with x hx
      rw [← ofReal_norm, norm_fderiv_norm_eq_one (fun h => hx (by simp [h]))]; simp
    rw [lintegral_congr_ae (ae_restrict_of_ae hne)]
    simp
  simp_rw [hF] at hc
  rw [hL, lintegral_indicator measurableSet_Ioo, lintegral_mul_const _
    (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal t ^ (n - 1)),
    lintegral_Ioo_pow hn] at hc
  have hn0 : (n : ℝ≥0∞) * ENNReal.ofReal (1 / n) = 1 := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hnpos.le, mul_one_div_cancel hnpos.ne',
      ENNReal.ofReal_one]
  rw [h1, hc]
  calc (n : ℝ≥0∞) * (ENNReal.ofReal (1 / n) * (μHE[n - 1] : Measure (𝔼 n)) A)
      = ((n : ℝ≥0∞) * ENNReal.ofReal (1 / n)) * (μHE[n - 1] : Measure (𝔼 n)) A := by ring
    _ = _ := by rw [hn0, one_mul]

/-- **Mathlib's sphere measure is `H^{n-1}`** (the link between Mathlib's polar coordinates and
Evans–Gariepy, Theorem 3.12): for `n ≥ 1` and `r > 0`, `H^{n-1}` restricted to the sphere
`∂B(r)` is `r^{n-1}` times the image, under `u ↦ r u`, of `volume.toSphere` on the unit sphere.
The case `r = 1` says that `volume.toSphere` is `H^{n-1}` on the unit sphere. -/
theorem euclideanHausdorffMeasure_restrict_sphere_eq_map_toSphere {n : ℕ} [NeZero n]
    {r : ℝ} (hr : 0 < r) :
    (μHE[n - 1] : Measure (𝔼 n)).restrict (Metric.sphere (0 : 𝔼 n) r) =
      ENNReal.ofReal (r ^ (n - 1)) •
        Measure.map (fun u : Metric.sphere (0 : 𝔼 n) 1 => r • (u : 𝔼 n))
          (volume : Measure (𝔼 n)).toSphere := by
  have hmeas : Measurable fun u : sphere (0 : 𝔼 n) 1 => r • (u : 𝔼 n) :=
    (show Continuous fun u : sphere (0 : 𝔼 n) 1 => r • (u : 𝔼 n) by fun_prop).measurable
  refine Measure.ext fun B hB => ?_
  rw [Measure.restrict_apply hB, Measure.smul_apply, Measure.map_apply hmeas hB, smul_eq_mul]
  set S : Set (sphere (0 : 𝔼 n) 1) := (fun u : sphere (0 : 𝔼 n) 1 => r • (u : 𝔼 n)) ⁻¹' B with hS
  have hSm : MeasurableSet S := hmeas hB
  rw [toSphere_apply_eq_euclideanHausdorffMeasure hSm]
  have himg : ((↑) '' S : Set (𝔼 n)) = r⁻¹ • (B ∩ sphere (0 : 𝔼 n) r) := by
    ext a
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨r • (u : 𝔼 n), ⟨hu, ?_⟩, by simp only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩
      have : ‖(u : 𝔼 n)‖ = 1 := by simp
      rw [mem_sphere_zero_iff_norm, norm_smul, this, Real.norm_of_nonneg hr.le, mul_one]
    · rintro ⟨x, ⟨hxB, hxs⟩, rfl⟩
      have hxn : ‖x‖ = r := by simpa using hxs
      have hn1 : ‖r⁻¹ • x‖ = 1 := by
        rw [norm_smul, hxn, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
      refine ⟨⟨r⁻¹ • x, by simp [hn1]⟩, ?_, rfl⟩
      change r • (r⁻¹ • x) ∈ B
      rwa [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [himg, Measure.euclideanHausdorffMeasure_smul₀ (n - 1) (inv_ne_zero hr.ne'),
    ENNReal.smul_def, smul_eq_mul, ← mul_assoc]
  have h2 : ENNReal.ofReal (r ^ (n - 1)) * ((‖r⁻¹‖₊ ^ (n - 1) : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, coe_nnnorm, norm_inv,
      Real.norm_of_nonneg hr.le, ← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← mul_pow,
      mul_inv_cancel₀ hr.ne', one_pow, ENNReal.ofReal_one]
  rw [h2, one_mul]

end AnalysisBase.GeometricMeasure
