/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel

/-!
# Torus convolution and approximation

A concrete compatibility theorem uses a Euclidean kernel supported in the fundamental cell.
Its periodic extension is defined by the measurable cell section. A separate theorem proves
convergence of Bochner averages of native torus `Lp` translations. Identifying those averages
with pointwise convolution for arbitrary `Lp` representatives is not asserted here.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal Convolution ContDiff

namespace AnalysisBase.Domains

noncomputable section

/-- Periodization of a kernel supported in the chosen cell, viewed as a torus function. -/
def cellKernel {d : ℕ} (κ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : UnitAddTorus (Fin d)) : ℝ :=
  κ (WithLp.toLp 2 (cellEquiv d z).val)

/-- The periodized kernel agrees with the original kernel on the fundamental cell. -/
theorem cellKernel_lift {d : ℕ} (κ : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ euclideanCell d) :
    cellKernel κ (torusQuotient d x) = κ x := by
  let y : Cell d := ⟨WithLp.ofLp x, by simpa [euclideanCell] using hx⟩
  exact periodize_cell d (fun y => κ (WithLp.toLp 2 y.val)) y

/-- The lift of the cell kernel is periodic, including at the selected seam values. -/
theorem cellKernel_periodic {d : ℕ} (κ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPeriodic (cellKernel κ ∘ torusQuotient d) := by
  intro k x
  simp only [Function.comp_def, torusQuotient_integer]

/-- Group convolution by a cell-supported periodized kernel equals Euclidean convolution
by the original kernel. The identity alone is also valid for totalized integrals; the next
result supplies existence for continuous data and compact kernels. -/
theorem cellKernel_convolution_lift {d : ℕ} (κ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hκ : Function.support κ ⊆ euclideanCell d) (f : UnitAddTorus (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (cellKernel κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, torusMeasure d] f)
        (torusQuotient d x) =
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f ∘ torusQuotient d)) x := by
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [integral_lift]
  calc
    (∫ y in euclideanCell d,
        cellKernel κ (torusQuotient d y) * f (torusQuotient d x - torusQuotient d y)) =
        ∫ y in euclideanCell d, κ y * f (torusQuotient d (x - y)) := by
      apply setIntegral_congr_fun
      · exact (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc).preimage
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous.measurable
      · intro y hy
        dsimp only
        rw [cellKernel_lift κ hy]
        rfl
    _ = ∫ y, κ y * (f ∘ torusQuotient d) (x - y) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have : κ y = 0 := Function.notMem_support.mp (fun h => hy (hκ h))
      simp [this]

/-- Compact smooth kernels smooth periodic locally integrable Euclidean functions, with
convolution existence included explicitly. -/
theorem smoothPeriodic_convolution {d : ℕ} {κ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hκ : HasCompactSupport κ) (hκs : ContDiff ℝ ∞ κ)
    (hf : LocallyIntegrable f volume) (hfp : IsPeriodic f) :
    ConvolutionExists κ f (ContinuousLinearMap.lsmul ℝ ℝ) volume ∧
      ContDiff ℝ ∞ (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) ∧
      IsPeriodic (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) := by
  refine ⟨hκ.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hκs.continuous hf,
    hκ.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hκs hf, ?_⟩
  intro k x
  simp only [convolution_def]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  dsimp only
  rw [show x + WithLp.toLp 2 (fun i => (k i : ℝ)) - y =
      (x - y) + WithLp.toLp 2 (fun i => (k i : ℝ)) by abel, hfp k]

/-- The Euclidean quotient map is continuous. -/
theorem torusQuotient_continuous (d : ℕ) : Continuous (torusQuotient d) := by
  apply continuous_pi
  intro i
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp
    ((continuous_apply i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous)

/-- Cell periodization of a continuous Euclidean kernel is measurable. -/
theorem cellKernel_measurable {d : ℕ} {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hκ : Continuous κ) : Measurable (cellKernel κ) := by
  exact hκ.measurable.comp
    ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
      (measurable_subtype_coe.comp (cellEquiv d).measurable))

/-- For compact smooth cell-supported kernels and continuous torus data, both convolutions
exist and their common Euclidean lift is smooth and periodic. Thus the compatibility theorem
is not relying on the default value of a nonintegrable convolution. -/
theorem cellKernel_smoothing {d : ℕ} {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hκc : HasCompactSupport κ) (hκs : ContDiff ℝ ∞ κ)
    (hκQ : Function.support κ ⊆ euclideanCell d)
    {f : UnitAddTorus (Fin d) → ℝ} (hf : Continuous f) :
    ConvolutionExists (cellKernel κ) f (ContinuousLinearMap.lsmul ℝ ℝ) (torusMeasure d) ∧
      ConvolutionExists κ (f ∘ torusQuotient d) (ContinuousLinearMap.lsmul ℝ ℝ) volume ∧
      ContDiff ℝ ∞ (fun x =>
        (cellKernel κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, torusMeasure d] f)
          (torusQuotient d x)) ∧
      IsPeriodic (fun x =>
        (cellKernel κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, torusMeasure d] f)
          (torusQuotient d x)) := by
  have hlift : Continuous (f ∘ torusQuotient d) := hf.comp (torusQuotient_continuous d)
  have hper : IsPeriodic (f ∘ torusQuotient d) := by
    intro k x
    simp only [Function.comp_def, torusQuotient_integer]
  obtain ⟨hex, hs, hp⟩ := smoothPeriodic_convolution hκc hκs hlift.locallyIntegrable hper
  have hgroup : ConvolutionExists (cellKernel κ) f
      (ContinuousLinearMap.lsmul ℝ ℝ) (torusMeasure d) := by
    intro z
    let x := WithLp.toLp 2 (cellEquiv d z).val
    have hxz : torusQuotient d x = z := (cellEquiv d).symm_apply_apply z
    have hm : AEStronglyMeasurable (fun a => cellKernel κ a * f (z - a))
        (torusMeasure d) :=
      ((cellKernel_measurable hκs.continuous).mul
        (hf.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    change Integrable (fun a => cellKernel κ a * f (z - a)) (torusMeasure d)
    apply ((torusQuotient_measurePreserving d).integrable_comp hm).mp
    apply (hex x).integrable.integrableOn.congr
    filter_upwards [ae_restrict_mem
      ((MeasurableSet.univ_pi' fun _ => measurableSet_Ioc).preimage
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous.measurable)] with y hy
    change κ y * f (torusQuotient d (x - y)) =
      cellKernel κ (torusQuotient d y) * f (z - torusQuotient d y)
    rw [cellKernel_lift κ hy, ← hxz]
    rfl
  refine ⟨hgroup, hex, ?_, ?_⟩
  · simpa only [cellKernel_convolution_lift κ hκQ f] using hs
  · simpa only [cellKernel_convolution_lift κ hκQ f] using hp

/-- Normalization is preserved when a cell-supported Euclidean kernel is periodized. -/
theorem integral_cellKernel {d : ℕ} (κ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hκQ : Function.support κ ⊆ euclideanCell d) :
    (∫ a, cellKernel κ a ∂torusMeasure d) = ∫ x, κ x := by
  rw [integral_lift]
  calc
    (∫ x in euclideanCell d, cellKernel κ (torusQuotient d x)) =
        ∫ x in euclideanCell d, κ x := by
      apply setIntegral_congr_fun
      · exact (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc).preimage
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous.measurable
      · intro x hx
        exact cellKernel_lift κ hx
    _ = ∫ x, κ x := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => Function.notMem_support.mp (fun h => hx (hκQ h)))

/-- The compatibility assumptions admit nonzero, normalized smooth kernels in every dimension.
The kernel is a standard normalized bump centered at `(1/2,…,1/2)` of outer radius `1/4`. -/
theorem exists_normalized_cellKernel (d : ℕ) :
    ∃ κ : EuclideanSpace ℝ (Fin d) → ℝ, HasCompactSupport κ ∧ ContDiff ℝ ∞ κ ∧
      Function.support κ ⊆ euclideanCell d ∧ (∀ x, 0 ≤ κ x) ∧
      (∫ x, κ x) = 1 ∧ (∫ a, cellKernel κ a ∂torusMeasure d) = 1 := by
  let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
  let b : ContDiffBump c :=
    { rIn := 1 / 8, rOut := 1 / 4, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  have hQ : Function.support (b.normed volume) ⊆ euclideanCell d := by
    rw [b.support_normed_eq]
    intro x hx i
    have hd : dist (x i) (c i) < (1 / 4 : ℝ) :=
      (PiLp.dist_apply_le x c i).trans_lt hx
    have habs : |x i - (1 / 2 : ℝ)| < 1 / 4 := by
      simpa only [Real.dist_eq] using hd
    obtain ⟨hl, hu⟩ := abs_lt.mp habs
    constructor <;> linarith
  refine ⟨b.normed volume, b.hasCompactSupport_normed, b.contDiff_normed, hQ,
    b.nonneg_normed, b.integral_normed, ?_⟩
  rw [integral_cellKernel _ hQ, b.integral_normed]

/-- A kernel acts directly on native torus `Lp` classes by a Bochner average of translations.
This definition does not choose pointwise representatives of the result. -/
def torusAverage {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (κ : UnitAddTorus (Fin d) → ℝ) (u : Lp ℝ p (torusMeasure d)) :
    Lp ℝ p (torusMeasure d) :=
  ∫ a, κ a • torusTranslate (-a) u ∂torusMeasure d

/-- Continuous kernels give genuine Bochner integrals of `Lp` translations. -/
theorem integrable_torusAverage {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {κ : UnitAddTorus (Fin d) → ℝ} (hκ : Continuous κ)
    (u : Lp ℝ p (torusMeasure d)) :
    Integrable (fun a => κ a • torusTranslate (-a) u) (torusMeasure d) := by
  have hc : Continuous (fun a => κ a • torusTranslate (-a) u) :=
    hκ.smul ((torusTranslate_continuous hp u).comp continuous_neg)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Approximate identities converge in native torus `Lp`, for `1 ≤ p < ∞`.
The hypotheses are continuous nonnegative normalized kernels whose mass concentrates at zero
in the explicit uniform-away-from-zero sense. This is convergence of `torusAverage`; a theorem
identifying it with a pointwise convolution representative is a separate interface obligation. -/
theorem torusAverage_tendsto {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {ι : Type*} {l : Filter ι}
    {κ : ι → UnitAddTorus (Fin d) → ℝ}
    (hc : ∀ i, Continuous (κ i))
    (hn : ∀ᶠ i in l, ∀ a, 0 ≤ κ i a)
    (hi : ∀ i, ∫ a, κ i a ∂torusMeasure d = 1)
    (hl : ∀ s : Set (UnitAddTorus (Fin d)), IsOpen s → 0 ∈ s →
      TendstoUniformlyOn κ 0 l sᶜ)
    (u : Lp ℝ p (torusMeasure d)) :
    Tendsto (fun i => torusAverage (κ i) u) l (𝓝 u) := by
  have hg : Continuous (fun a => torusTranslate (-a) u) :=
    (torusTranslate_continuous hp u).comp continuous_neg
  have hzero : torusTranslate (0 : UnitAddTorus (Fin d)) u = u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving u
      (measurePreserving_add_right (torusMeasure d) (0 : UnitAddTorus (Fin d)))] with a ha
    simpa [torusTranslate] using ha
  have hlim : Tendsto (fun a => torusTranslate (-a) u) (𝓝 0) (𝓝 u) := by
    simpa only [neg_zero, hzero] using hg.tendsto (0 : UnitAddTorus (Fin d))
  apply tendsto_integral_peak_smul_of_integrable_of_tendsto
      (t := univ) MeasurableSet.univ (Filter.univ_mem) (measure_ne_top _ _) hn hl
  · simpa only [setIntegral_univ, hi] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1))
  · exact Filter.Eventually.of_forall fun i => (hc i).aestronglyMeasurable
  · exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact hlim

/-- A concrete continuous approximate identity: normalized powers of `exp (-dist a 0)`.
Smoothness is not claimed for this distance-based kernel. -/
def torusDistanceKernel (d n : ℕ) (a : UnitAddTorus (Fin d)) : ℝ :=
  (∫ b, Real.exp (-dist b (0 : UnitAddTorus (Fin d))) ^ n ∂torusMeasure d)⁻¹ *
    Real.exp (-dist a 0) ^ n

/-- The explicit distance kernels are continuous, nonnegative, and genuinely normalized. -/
theorem torusDistanceKernel_properties (d n : ℕ) :
    Continuous (torusDistanceKernel d n) ∧ (∀ a, 0 ≤ torusDistanceKernel d n a) ∧
      (∫ a, torusDistanceKernel d n a ∂torusMeasure d) = 1 := by
  have hc : Continuous (fun a : UnitAddTorus (Fin d) => Real.exp (-dist a 0) ^ n) := by
    fun_prop
  have hpos : 0 < ∫ a : UnitAddTorus (Fin d), Real.exp (-dist a 0) ^ n ∂torusMeasure d := by
    rw [integral_pos_iff_support_of_nonneg
      (fun a => (pow_pos (Real.exp_pos _) n).le)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hs : Function.support (fun a : UnitAddTorus (Fin d) => Real.exp (-dist a 0) ^ n) =
        univ := by
      ext a
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (pow_pos (Real.exp_pos _) n).ne'
    rw [hs]
    simp
  refine ⟨continuous_const.mul hc, ?_, ?_⟩
  · intro a
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (pow_pos (Real.exp_pos _) n).le
  · change (∫ a, _⁻¹ * Real.exp (-dist a (0 : UnitAddTorus (Fin d))) ^ n
        ∂torusMeasure d) = 1
    rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

/-- A concrete sequence of averaging operators converges to every finite-exponent torus Lp class.
This establishes a nonvacuous approximation result; it does not assert smooth outputs. -/
theorem torusDistanceAverage_tendsto {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Lp ℝ p (torusMeasure d)) :
    Tendsto (fun n : ℕ => torusAverage (torusDistanceKernel d n) u) atTop (𝓝 u) := by
  have hg : Continuous (fun a => torusTranslate (-a) u) :=
    (torusTranslate_continuous hp u).comp continuous_neg
  have hzero : torusTranslate (0 : UnitAddTorus (Fin d)) u = u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving u
      (measurePreserving_add_right (torusMeasure d) (0 : UnitAddTorus (Fin d)))] with a ha
    simpa [torusTranslate] using ha
  have hc : Continuous (fun a : UnitAddTorus (Fin d) => Real.exp (-dist a 0)) := by
    fun_prop
  have hpeak : ∀ a : UnitAddTorus (Fin d), a ∈ (univ : Set _) → a ≠ 0 →
      Real.exp (-dist a 0) < Real.exp (-dist (0 : UnitAddTorus (Fin d)) 0) := by
    intro a _ ha
    apply Real.exp_lt_exp.mpr
    simpa using neg_lt_zero.mpr (dist_pos.mpr ha)
  have h := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ := torusMeasure d) (x₀ := (0 : UnitAddTorus (Fin d))) isCompact_univ
    hc.continuousOn hpeak (fun a _ => (Real.exp_pos _).le) (by simp)
    (by simp) hg.continuousOn
  simpa only [setIntegral_univ, neg_zero, hzero, torusAverage, torusDistanceKernel,
    mul_smul, integral_smul] using h

end

end AnalysisBase.Domains
