/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusSmoothing
import AnalysisBase.Domains.TorusWeakDerivative
import AnalysisBase.Sobolev.Torus

/-!
# Pointwise representatives of torus averaging operators

The Bochner average of native torus `Lp` translations agrees almost everywhere
with pointwise convolution. Smooth periodic peak kernels yield approximation
of every Sobolev element in the full graph norm, including the endpoint p = 1.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal Convolution ContDiff

namespace AnalysisBase.Sobolev.TorusDensity

open AnalysisBase.Domains

noncomputable section

/-- Continuous kernels and native `Lp` representatives give an integrable convolution
integrand on the product torus. In particular, Fubini applies to its two integrals. -/
theorem integrable_convolution_prod {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {κ : UnitAddTorus (Fin d) → ℝ} (hκ : Continuous κ)
    (u : Lp ℝ p (torusMeasure d)) :
    Integrable (fun z : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      κ z.1 * u (z.2 - z.1)) ((torusMeasure d).prod (torusMeasure d)) := by
  have hu : Integrable u (torusMeasure d) := (Lp.memLp u).integrable (Fact.out : 1 ≤ p)
  have hm : StronglyMeasurable (fun z : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      κ z.1 * u (z.2 - z.1)) :=
    (hκ.stronglyMeasurable.comp_measurable measurable_fst).mul
      ((Lp.stronglyMeasurable u).comp_measurable (measurable_snd.sub measurable_fst))
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · apply Eventually.of_forall
    intro a
    simpa only [Function.comp_def, sub_eq_add_neg] using
      ((measurePreserving_add_right (torusMeasure d) (-a)).integrable_comp_of_integrable
        hu).const_mul (κ a)
  · have hnorm (a : UnitAddTorus (Fin d)) :
        (∫ x, ‖κ a * u (x - a)‖ ∂torusMeasure d) =
          ‖κ a‖ * ∫ x, ‖u x‖ ∂torusMeasure d := by
      simp_rw [norm_mul, integral_const_mul, sub_eq_add_neg]
      rw [integral_add_right_eq_self (fun x => ‖u x‖) (-a)]
    simp_rw [hnorm]
    exact (hκ.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_const _

private theorem testPairing_indicator_apply {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : Set (UnitAddTorus (Fin d))} (hs : MeasurableSet s)
    (u : Lp ℝ p (torusMeasure d)) :
    Torus.testPairing ((memLp_const (1 : ℝ) :
      MemLp (fun _ : UnitAddTorus (Fin d) => (1 : ℝ)) ⊤ (torusMeasure d)).indicator
        hs.nullMeasurableSet) u =
      ∫ x in s, u x ∂torusMeasure d := by
  rw [Torus.testPairing_apply, ← integral_indicator hs]
  congr 1
  ext x
  by_cases hx : x ∈ s <;> simp [hx]

/-- The native Bochner average has the expected pointwise convolution representative.
The convolution integrand is product-integrable, so this equality does not use
nonintegrable integrals that happen to have the default value zero. -/
theorem torusAverage_ae_eq_convolution {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {κ : UnitAddTorus (Fin d) → ℝ} (hκ : Continuous κ)
    (u : Lp ℝ p (torusMeasure d)) :
    (torusAverage κ u : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, torusMeasure d] (u : _ → ℝ)) := by
  have hprod := integrable_convolution_prod hκ u
  have hconv : Integrable
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, torusMeasure d] (u : _ → ℝ))
      (torusMeasure d) := by
    change Integrable (fun x => ∫ a, κ a * u (x - a) ∂torusMeasure d) (torusMeasure d)
    exact hprod.integral_prod_right
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable (Fact.out : 1 ≤ p)) hconv
  intro s hs _
  let L : Lp ℝ p (torusMeasure d) →L[ℝ] ℝ :=
    Torus.testPairing ((memLp_const (1 : ℝ) :
      MemLp (fun _ : UnitAddTorus (Fin d) => (1 : ℝ)) ⊤ (torusMeasure d)).indicator
        hs.nullMeasurableSet)
  have hL (v : Lp ℝ p (torusMeasure d)) : L v = ∫ x in s, v x ∂torusMeasure d :=
    testPairing_indicator_apply hs v
  rw [← hL, torusAverage, ← L.integral_comp_comm (integrable_torusAverage hp hκ u)]
  simp_rw [hL]
  have hrep (a : UnitAddTorus (Fin d)) :
      (κ a • torusTranslate (-a) u : Lp ℝ p (torusMeasure d)) =ᵐ[torusMeasure d]
        (fun x => κ a * u (x - a)) := by
    filter_upwards [Lp.coeFn_smul (κ a) (torusTranslate (-a) u),
      Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right (torusMeasure d) (-a))]
      with x hx hy
    rw [hx]
    simpa only [Pi.smul_apply, smul_eq_mul, Function.comp_def, sub_eq_add_neg,
      torusTranslate] using congrArg (κ a * ·) hy
  have hinner (a : UnitAddTorus (Fin d)) :
      (∫ x in s, (κ a • torusTranslate (-a) u : Lp ℝ p (torusMeasure d)) x
        ∂torusMeasure d) = ∫ x in s, κ a * u (x - a) ∂torusMeasure d :=
    integral_congr_ae (ae_restrict_of_ae (hrep a))
  simp_rw [hinner]
  exact integral_integral_swap
    (hprod.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))

/-- Reflection preserves normalized product Haar measure. -/
private instance torusNegInvariant (d : ℕ) : (torusMeasure d).IsNegInvariant := by
  constructor
  exact (measurePreserving_pi (fun _ : Fin d => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle)
    (fun _ => Measure.measurePreserving_neg AddCircle.haarAddCircle)).map_eq

/-- Convolution with a continuous kernel exists everywhere and is continuous, even
when the input is only an `Lp` class. -/
theorem continuous_convolution {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {κ : UnitAddTorus (Fin d) → ℝ} (hκ : Continuous κ)
    (u : Lp ℝ p (torusMeasure d)) :
    ConvolutionExists κ (u : _ → ℝ) (ContinuousLinearMap.lsmul ℝ ℝ) (torusMeasure d) ∧
      Continuous (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, torusMeasure d] (u : _ → ℝ)) := by
  have hu := ((Lp.memLp u).integrable (Fact.out : 1 ≤ p)).locallyIntegrable
  exact ⟨(HasCompactSupport.of_compactSpace κ).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) hκ hu,
    (HasCompactSupport.of_compactSpace κ).continuous_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) hκ hu⟩

/-- Convolution by the explicit distance kernels converges to every finite-exponent
native torus `Lp` representative. These kernels give continuous, not yet smooth, outputs. -/
theorem torusDistanceConvolution_tendsto {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Lp ℝ p (torusMeasure d)) :
    Tendsto (fun n : ℕ => eLpNorm
      ((torusDistanceKernel d n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, torusMeasure d]
        (u : _ → ℝ)) - (u : _ → ℝ)) p (torusMeasure d)) atTop (𝓝 0) := by
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (fun n => torusAverage (torusDistanceKernel d n) u) u).mp
      (torusDistanceAverage_tendsto hp u)
  convert h using 1
  ext n
  apply eLpNorm_congr_ae
  exact ((torusAverage_ae_eq_convolution hp (torusDistanceKernel_properties d n).1 u).sub
    (ae_eq_refl u)).symm

/-- The Euclidean quotient is an open quotient map, so continuous periodic functions
really descend continuously despite the discontinuity of the chosen cell section. -/
theorem torusQuotient_isOpenQuotientMap (d : ℕ) :
    IsOpenQuotientMap (torusQuotient d) := by
  exact (IsOpenQuotientMap.piMap (fun _ : Fin d =>
    (QuotientAddGroup.isOpenQuotientMap_mk :
      IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle))))).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toHomeomorph.isOpenQuotientMap

/-- A smooth periodic test has a continuous native torus descent. -/
theorem continuous_toTorus {d : ℕ} (φ : SmoothPeriodic d) : Continuous φ.toTorus := by
  apply (torusQuotient_isOpenQuotientMap d).continuous_comp_iff.mp
  simpa only [Function.comp_def, φ.toTorus_lift] using φ.smooth.continuous

private theorem measurableSet_euclideanCell (d : ℕ) : MeasurableSet (euclideanCell d) := by
  exact (MeasurableSet.univ_pi' fun _ : Fin d =>
    (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))).preimage
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable

/-- A smooth periodic kernel smooths every native `Lp` class. The proof integrates
on the cell with a fixed smooth cutoff, avoiding any global integrability assumption
on the periodic Euclidean lift of the input. -/
theorem contDiff_convolution_lift {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : SmoothPeriodic d) (u : Lp ℝ p (torusMeasure d)) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) =>
      (φ.toTorus ⋆[ContinuousLinearMap.lsmul ℝ ℝ, torusMeasure d] (u : _ → ℝ))
        (torusQuotient d x)) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := u ∘ torusQuotient d
  let μ := volume.restrict (euclideanCell d)
  have hf : Integrable f μ := (torusQuotient_measurePreserving d).integrable_comp_of_integrable
    ((Lp.memLp u).integrable (Fact.out : 1 ≤ p))
  obtain ⟨C, hC⟩ := continuous_boundedOn_cell
    (continuous_norm : Continuous (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖))
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    { rIn := |C| + 1
      rOut := |C| + 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hb (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ euclideanCell d) : b (-y) = 1 := by
    apply b.one_of_mem_closedBall
    change dist (-y) 0 ≤ |C| + 1
    rw [dist_zero_right, norm_neg]
    have := hC y hy
    simp only [norm_norm] at this
    linarith [le_abs_self C]
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x t => b t * φ (x + t)
  have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
    (b.contDiff.comp contDiff_snd).mul (φ.smooth.comp (contDiff_fst.add contDiff_snd))
  have hs : ContDiff ℝ ∞ (fun x =>
      (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g x) 0) := by
    rw [← contDiffOn_univ]
    apply contDiffOn_convolution_right_with_param_comp
      (ContinuousLinearMap.lsmul ℝ ℝ) contDiffOn_const isOpen_univ b.hasCompactSupport
    · intro x t _ ht
      simp only [g, image_eq_zero_of_notMem_tsupport ht, zero_mul]
    · exact hf.locallyIntegrable
    · exact hg.contDiffOn
  convert hs using 1
  ext x
  rw [convolution_lsmul_swap, integral_lift]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  apply setIntegral_congr_fun (measurableSet_euclideanCell d)
  intro y hy
  change φ.toTorus (torusQuotient d (x - y)) * u (torusQuotient d y) =
    u (torusQuotient d y) * (b (0 - y) * φ (x + (0 - y)))
  rw [φ.toTorus_lift]
  simp only [zero_sub, hb y hy, one_mul, ← sub_eq_add_neg, mul_comm]

/-- The smooth periodic representative of convolution by a smooth periodic kernel. -/
def smoothConvolution {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : SmoothPeriodic d) (u : Lp ℝ p (torusMeasure d)) : SmoothPeriodic d where
  toFun x := (φ.toTorus ⋆[ContinuousLinearMap.lsmul ℝ ℝ, torusMeasure d]
    (u : _ → ℝ)) (torusQuotient d x)
  smooth := contDiff_convolution_lift φ u
  periodic := by
    intro k x
    simp only [torusQuotient_integer]

/-- Smooth periodic convolution is the representative of the native average. -/
theorem torusAverage_ae_eq_smoothConvolution {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (φ : SmoothPeriodic d) (u : Lp ℝ p (torusMeasure d)) :
    (torusAverage φ.toTorus u : _ → ℝ) =ᵐ[torusMeasure d]
      (smoothConvolution φ u).toTorus := by
  have heq : (smoothConvolution φ u).toTorus =
      (φ.toTorus ⋆[ContinuousLinearMap.lsmul ℝ ℝ, torusMeasure d] (u : _ → ℝ)) := by
    ext x
    change (φ.toTorus ⋆[ContinuousLinearMap.lsmul ℝ ℝ, torusMeasure d] (u : _ → ℝ))
      (torusQuotient d (torusSection d x)) = _
    rw [show torusQuotient d (torusSection d x) = x from
      (cellEquiv d).symm_apply_apply x]
  rw [heq]
  exact torusAverage_ae_eq_convolution hp (continuous_toTorus φ) u

/-- A positive smooth periodic function with a unique torus maximum at zero. -/
def torusSmoothPeak (d : ℕ) : SmoothPeriodic d where
  toFun x := Real.exp (∑ i : Fin d, (Real.cos (2 * Real.pi * x i) - 1))
  smooth := by fun_prop
  periodic := by
    intro k x
    dsimp only
    apply congrArg Real.exp
    apply Finset.sum_congr rfl
    intro i _
    change Real.cos (2 * Real.pi * (x i + (k i : ℝ))) - 1 = _
    rw [show 2 * Real.pi * (x i + (k i : ℝ)) =
      2 * Real.pi * x i + (k i : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]

private theorem torusSmoothPeak_zero (d : ℕ) : (torusSmoothPeak d).toTorus 0 = 1 := by
  have h := (torusSmoothPeak d).toTorus_lift 0
  rw [show torusQuotient d 0 = 0 from by ext i; simp [torusQuotient]] at h
  simpa [torusSmoothPeak] using h

private theorem torusSmoothPeak_pos (d : ℕ) (a : UnitAddTorus (Fin d)) :
    0 < (torusSmoothPeak d).toTorus a := Real.exp_pos _

private theorem torusSmoothPeak_lt {d : ℕ} (a : UnitAddTorus (Fin d)) (ha : a ≠ 0) :
    (torusSmoothPeak d).toTorus a < (torusSmoothPeak d).toTorus 0 := by
  rw [torusSmoothPeak_zero]
  change Real.exp (∑ i : Fin d,
    (Real.cos (2 * Real.pi * (torusSection d a) i) - 1)) < 1
  rw [Real.exp_lt_one_iff]
  have hex : ∃ i : Fin d, Real.cos (2 * Real.pi * (torusSection d a) i) ≠ 1 := by
    by_contra! h
    apply ha
    have hq : torusQuotient d (torusSection d a) = a := (cellEquiv d).symm_apply_apply a
    rw [← hq]
    ext i
    apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp (h i)
    refine ⟨n, ?_⟩
    have hx : (n : ℝ) = (torusSection d a) i := by
      nlinarith [Real.pi_pos]
    simpa only [zsmul_eq_mul, mul_one] using hx
  obtain ⟨i, hi⟩ := hex
  have hs := Finset.sum_lt_sum
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) =>
      sub_nonpos.mpr (Real.cos_le_one (2 * Real.pi * (torusSection d a) j)))
    ⟨i, Finset.mem_univ _, sub_neg.mpr
      (lt_of_le_of_ne (Real.cos_le_one _) hi)⟩
  simpa using hs

/-- Normalized powers of a smooth peak form a smooth approximate identity on the torus. -/
def torusSmoothKernel (d n : ℕ) : SmoothPeriodic d where
  toFun x := (∫ a, (torusSmoothPeak d).toTorus a ^ n ∂torusMeasure d)⁻¹ *
    (torusSmoothPeak d x) ^ n
  smooth := contDiff_const.mul ((torusSmoothPeak d).smooth.pow n)
  periodic := by
    intro k x
    dsimp only
    rw [(torusSmoothPeak d).periodic k x]

/-- The smooth kernels are nonnegative and genuinely normalized. -/
theorem torusSmoothKernel_properties (d n : ℕ) :
    (∀ a, 0 ≤ (torusSmoothKernel d n).toTorus a) ∧
      (∫ a, (torusSmoothKernel d n).toTorus a ∂torusMeasure d) = 1 := by
  have hc : Continuous (fun a => (torusSmoothPeak d).toTorus a ^ n) :=
    (continuous_toTorus _).pow n
  have hpos : 0 < ∫ a, (torusSmoothPeak d).toTorus a ^ n ∂torusMeasure d := by
    rw [integral_pos_iff_support_of_nonneg (fun a => (pow_pos (torusSmoothPeak_pos d a) n).le)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hs : Function.support (fun a => (torusSmoothPeak d).toTorus a ^ n) = univ := by
      ext a
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (pow_pos (torusSmoothPeak_pos d a) n).ne'
    rw [hs]
    simp
  constructor
  · intro a
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (pow_pos (torusSmoothPeak_pos d a) n).le
  · change (∫ a, _⁻¹ * (torusSmoothPeak d).toTorus a ^ n ∂torusMeasure d) = 1
    rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

/-- Smooth-kernel averages converge to every native torus `Lp` class for finite p. -/
theorem torusSmoothAverage_tendsto {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Lp ℝ p (torusMeasure d)) :
    Tendsto (fun n : ℕ => torusAverage (torusSmoothKernel d n).toTorus u) atTop (𝓝 u) := by
  have hg : Continuous (fun a => torusTranslate (-a) u) :=
    (torusTranslate_continuous hp u).comp continuous_neg
  have hzero : torusTranslate (0 : UnitAddTorus (Fin d)) u = u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving u
      (measurePreserving_add_right (torusMeasure d) (0 : UnitAddTorus (Fin d)))] with a ha
    simpa [torusTranslate] using ha
  have h := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ := torusMeasure d) (x₀ := (0 : UnitAddTorus (Fin d))) isCompact_univ
    (continuous_toTorus (torusSmoothPeak d)).continuousOn
    (fun a _ ha => torusSmoothPeak_lt a ha)
    (fun a _ => (torusSmoothPeak_pos d a).le) (torusSmoothPeak_pos d 0)
    (by simp) hg.continuousOn
  simpa only [setIntegral_univ, neg_zero, hzero, torusAverage, torusSmoothKernel,
    SmoothPeriodic.toTorus, mul_smul, integral_smul] using h

/-- The smooth convolution represents the averaged Sobolev function class. -/
theorem value_ofSmooth_smoothConvolution {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (φ : SmoothPeriodic d) (u : Torus.W1p d p) :
    Torus.value (Torus.ofSmooth p (smoothConvolution φ (Torus.value u))) =
      torusAverage φ.toTorus (Torus.value u) := by
  apply Lp.ext
  exact (Torus.value_ofSmooth p _).trans
    (torusAverage_ae_eq_smoothConvolution hp φ (Torus.value u)).symm

/-- The classical derivative of a smooth convolution is the convolution of the weak derivative. -/
theorem gradient_ofSmooth_smoothConvolution {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (φ : SmoothPeriodic d) (u : Torus.W1p d p) (i : Fin d) :
    Torus.gradient i (Torus.ofSmooth p (smoothConvolution φ (Torus.value u))) =
      torusAverage φ.toTorus (Torus.gradient i u) := by
  have h := Torus.hasWeakDeriv_torusAverage hp (continuous_toTorus φ) u i
  rw [← value_ofSmooth_smoothConvolution hp φ u] at h
  apply Lp.ext
  exact (Torus.hasWeakDeriv (Torus.ofSmooth p (smoothConvolution φ (Torus.value u))) i).unique h

/-- Smooth periodic functions approximate every Sobolev element in its full graph norm.
Both the function and all coordinate weak derivatives converge in native Haar `Lp`. -/
theorem smoothApproximation_tendsto {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Torus.W1p d p) :
    Tendsto (fun n : ℕ => Torus.ofSmooth p
      (smoothConvolution (torusSmoothKernel d n) (Torus.value u))) atTop (𝓝 u) := by
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n : ℕ =>
    (Torus.value (Torus.ofSmooth p (smoothConvolution (torusSmoothKernel d n) (Torus.value u))),
      fun i => Torus.gradient i
        (Torus.ofSmooth p (smoothConvolution (torusSmoothKernel d n) (Torus.value u)))))
      atTop (𝓝 (Torus.value u, fun i => Torus.gradient i u))
  simp_rw [value_ofSmooth_smoothConvolution hp, gradient_ofSmooth_smoothConvolution hp]
  exact (torusSmoothAverage_tendsto hp (Torus.value u)).prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => torusSmoothAverage_tendsto hp (Torus.gradient i u))

/-- Smooth globally periodic functions are dense in W¹,p on the hybrid torus, `1 ≤ p < ∞`. -/
theorem denseRange_ofSmooth (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    DenseRange (Torus.ofSmooth (d := d) p) := by
  intro u
  exact mem_closure_of_tendsto (smoothApproximation_tendsto hp u)
    (Eventually.of_forall fun n =>
      ⟨smoothConvolution (torusSmoothKernel d n) (Torus.value u), rfl⟩)

/-- Every torus Sobolev element has a smooth periodic approximation at any positive tolerance. -/
theorem exists_smooth_norm_sub_lt {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Torus.W1p d p) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : SmoothPeriodic d, ‖Torus.ofSmooth p φ - u‖ < ε := by
  simpa only [dist_eq_norm, norm_sub_rev] using
    (Metric.denseRange_iff.mp (denseRange_ofSmooth d p hp)) u ε hε

end

end AnalysisBase.Sobolev.TorusDensity
