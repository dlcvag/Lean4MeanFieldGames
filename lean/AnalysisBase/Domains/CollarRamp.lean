/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.C2CollarProjection
import AnalysisBase.Sobolev.OpenWeakLipschitz

/-!
# The ramp identity for the inner strips of a `C²` domain

For a `C²` collar `C2Collar Ω δ U` of a bounded domain `Ω`, with `d = signedDist Ω`, the inner
strip is `innerStrip Ω ε = {x | 0 < d x ∧ d x < ε}` and the ramp is
`ramp Ω ε x = max 0 (min 1 (d x / ε))`.  The ramp is globally `1/ε`-Lipschitz, vanishes off `Ω`,
equals `d / ε` on the strip and `1` beyond it.

* `ramp_identity`: for a `C¹` vector field `F` and `0 < ε ≤ δ`,
  `ε⁻¹ ∫_{S_ε} ⟪∇d, F⟫ = -∫_Ω ramp * div F`, by integrating the ramp by parts against `F`.
* `tendsto_strip_integral_div`: hence `ε⁻¹ ∫_{S_ε} ⟪∇d, F⟫ → -∫_Ω div F` as `ε → 0⁺`.

No Hausdorff measure and no area formula are used.  The Haar measure `μ` is an arbitrary
additive Haar measure on the (Borel) space `E`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

namespace AnalysisBase.Domains

set_option linter.unusedSectionVars false

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E}

/-- The inner strip `{x | 0 < d x < ε}` of width `ε` inside `Ω`, `d = signedDist Ω`. -/
def innerStrip (Ω : Set E) (ε : ℝ) : Set E := {x | 0 < signedDist Ω x ∧ signedDist Ω x < ε}

/-- The ramp `max 0 (min 1 (d / ε))`: `0` off `Ω`, `d / ε` in the inner strip, `1` beyond it. -/
def ramp (Ω : Set E) (ε : ℝ) (x : E) : ℝ := max 0 (min 1 (signedDist Ω x / ε))

/-- The divergence of a vector field: the trace of its derivative. -/
def divergence (F : E → E) (x : E) : ℝ := LinearMap.trace ℝ E (fderiv ℝ F x).toLinearMap

theorem divergence_eq_sum (F : E → E) (x : E) :
    divergence F x = ∑ i, inner ℝ ((stdOrthonormalBasis ℝ E) i)
      (fderiv ℝ F x ((stdOrthonormalBasis ℝ E) i)) := by
  unfold divergence
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  rfl

theorem continuous_divergence {F : E → E} (hF : ContDiff ℝ 1 F) : Continuous (divergence F) := by
  have hc : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have e : divergence F = fun x => ∑ i, inner ℝ ((stdOrthonormalBasis ℝ E) i)
      (fderiv ℝ F x ((stdOrthonormalBasis ℝ E) i)) := funext (divergence_eq_sum F)
  rw [e]
  refine continuous_finsetSum _ fun i _ => ?_
  exact continuous_const.inner (hc.clm_apply continuous_const)

theorem isOpen_innerStrip (Ω : Set E) (ε : ℝ) : IsOpen (innerStrip Ω ε) :=
  (isOpen_lt continuous_const (signedDist_lipschitz Ω).continuous).inter
    (isOpen_lt (signedDist_lipschitz Ω).continuous continuous_const)

theorem ramp_nonneg (Ω : Set E) (ε : ℝ) (x : E) : 0 ≤ ramp Ω ε x := le_max_left _ _

theorem ramp_le_one (Ω : Set E) (ε : ℝ) (x : E) : ramp Ω ε x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem continuous_ramp (Ω : Set E) (ε : ℝ) : Continuous (ramp Ω ε) :=
  continuous_const.max (continuous_const.min
    ((signedDist_lipschitz Ω).continuous.div_const ε))

/-- The ramp is globally `1/ε`-Lipschitz. -/
theorem ramp_lipschitz (Ω : Set E) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal ε⁻¹) (ramp Ω ε) := by
  have h1 : LipschitzWith (Real.toNNReal ε⁻¹) (fun x => signedDist Ω x / ε) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h2 : |signedDist Ω x - signedDist Ω y| ≤ dist x y := by
      have := (signedDist_lipschitz Ω).dist_le_mul x y
      simpa [Real.dist_eq] using this
    rw [Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.2 hε.le)]
    calc |signedDist Ω x / ε - signedDist Ω y / ε|
        = ε⁻¹ * |signedDist Ω x - signedDist Ω y| := by
          rw [← sub_div, abs_div, abs_of_pos hε, div_eq_inv_mul]
      _ ≤ ε⁻¹ * dist x y := by gcongr
  exact (h1.const_min 1).const_max 0

section Collar

variable [Nontrivial E] {δ : ℝ} {U : Set E}

theorem ramp_eq_zero_of_notMem (h : C2Collar Ω δ U) {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ∉ Ω) :
    ramp Ω ε x = 0 := by
  have : signedDist Ω x ≤ 0 := by
    by_contra hc
    exact hx ((signedDist_pos_iff h.isOpen_domain h.frontier_nonempty).1 (not_le.1 hc))
  have h2 : signedDist Ω x / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg this hε.le
  exact max_eq_left ((min_le_right _ _).trans h2)

theorem ramp_eq_of_mem_innerStrip {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ∈ innerStrip Ω ε) :
    ramp Ω ε x = ε⁻¹ * signedDist Ω x := by
  have h0 : 0 ≤ signedDist Ω x / ε := (div_pos hx.1 hε).le
  have h1 : signedDist Ω x / ε ≤ 1 := by rw [div_le_one hε]; exact hx.2.le
  rw [ramp, min_eq_right h1, max_eq_right h0, div_eq_inv_mul]

/-- The derivative of the ramp, everywhere (no almost-everywhere differentiability is needed):
`D ramp x w = ε⁻¹ ⟪∇d x, w⟫` on the inner strip, and `0` elsewhere. -/
theorem fderiv_ramp_apply (h : C2Collar Ω δ U) {ε : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) (x w : E) :
    fderiv ℝ (ramp Ω ε) x w =
      (innerStrip Ω ε).indicator
        (fun y => ε⁻¹ * inner ℝ (gradient (signedDist Ω) y) w) x := by
  by_cases hd0 : signedDist Ω x ≤ 0
  · have hx : x ∉ innerStrip Ω ε := fun hx => absurd hx.1 (not_lt.2 hd0)
    rw [indicator_of_notMem hx]
    have hr : ramp Ω ε x = 0 := by
      have h2 : signedDist Ω x / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg hd0 hε.le
      exact max_eq_left ((min_le_right _ _).trans h2)
    have : IsLocalMin (ramp Ω ε) x :=
      Filter.Eventually.of_forall fun y => by rw [hr]; exact ramp_nonneg Ω ε y
    rw [this.fderiv_eq_zero]; rfl
  by_cases hdε : ε ≤ signedDist Ω x
  · have hx : x ∉ innerStrip Ω ε := fun hx => absurd hx.2 (not_lt.2 hdε)
    rw [indicator_of_notMem hx]
    have hr : ramp Ω ε x = 1 := by
      have h2 : 1 ≤ signedDist Ω x / ε := by rw [le_div_iff₀ hε]; linarith
      rw [ramp, min_eq_left h2, max_eq_right zero_le_one]
    have : IsLocalMax (ramp Ω ε) x :=
      Filter.Eventually.of_forall fun y => by rw [hr]; exact ramp_le_one Ω ε y
    rw [this.fderiv_eq_zero]; rfl
  push Not at hd0 hdε
  have hx : x ∈ innerStrip Ω ε := ⟨hd0, hdε⟩
  rw [indicator_of_mem hx]
  have hxU : x ∈ U := h.collar_subset (by
    change |signedDist Ω x| ≤ δ
    rw [abs_of_pos hd0]; linarith)
  have hev : ramp Ω ε =ᶠ[𝓝 x] fun y => ε⁻¹ * signedDist Ω y :=
    Filter.eventuallyEq_of_mem ((isOpen_innerStrip Ω ε).mem_nhds hx) fun y hy =>
      ramp_eq_of_mem_innerStrip hε hy
  rw [hev.fderiv_eq, fderiv_const_mul (h.differentiableAt hxU)]
  rw [smul_apply, smul_eq_mul, fderiv_apply_eq_inner]

/-- The ramp has compact support when `Ω` is bounded. -/
theorem hasCompactSupport_ramp (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) {ε : ℝ}
    (hε : 0 < ε) : HasCompactSupport (ramp Ω ε) := by
  have hs : Function.support (ramp Ω ε) ⊆ Ω := fun x hx => by
    by_contra hxΩ
    exact hx (ramp_eq_zero_of_notMem h hε hxΩ)
  exact hbdd.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) (closure_mono hs)

theorem ramp_eq_one {ε : ℝ} (hε : 0 < ε) {x : E} (hx : ε ≤ signedDist Ω x) : ramp Ω ε x = 1 := by
  have h2 : 1 ≤ signedDist Ω x / ε := by rw [le_div_iff₀ hε]; linarith
  rw [ramp, min_eq_left h2, max_eq_right zero_le_one]

section Measure

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A smooth cutoff, equal to `1` on a compact set `K`, with compact support inside an open `V`. -/
theorem exists_cutoff_one {K V : Set E} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ V ∧
      (∀ x ∈ K, χ x = 1) := by
  obtain ⟨r, hr, hsub⟩ := hK.exists_cthickening_subset_open hV hKV
  obtain ⟨χ, hχ, -, hsupp, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    isOpen_thickening hK.isClosed (self_subset_thickening hr K)
  have hts : tsupport χ ⊆ cthickening r K := by
    rw [tsupport, hsupp]; exact closure_thickening_subset_cthickening _ _
  exact ⟨χ, hχ, hK.cthickening.of_isClosed_subset (isClosed_tsupport χ) hts, hts.trans hsub,
    fun x hx => (h1 x).1 hx⟩

/-- **Ramp identity**, compactly supported fields. -/
theorem ramp_identity_of_hasCompactSupport (h : C2Collar Ω δ U) {ε : ℝ} (hε : 0 < ε)
    (hεδ : ε ≤ δ) {F : E → E} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    ε⁻¹ * ∫ x in innerStrip Ω ε, inner ℝ (gradient (signedDist Ω) x) (F x) ∂μ =
      -∫ x, ramp Ω ε x * divergence F x ∂μ := by
  set b := stdOrthonormalBasis ℝ E with hb
  have hL := ramp_lipschitz Ω hε
  obtain ⟨φ, hφdef⟩ : ∃ φ : Fin (Module.finrank ℝ E) → E → ℝ,
      ∀ i x, φ i x = inner ℝ (b i) (F x) := ⟨_, fun _ _ => rfl⟩
  have hφeq : ∀ i, φ i = fun x => inner ℝ (b i) (F x) := fun i => funext (hφdef i)
  have hφ : ∀ i, ContDiff ℝ 1 (φ i) := fun i => by
    rw [hφeq]; exact contDiff_const.inner ℝ hF
  have hφc : ∀ i, HasCompactSupport (φ i) := fun i => by
    rw [hφeq]; exact hc.comp_left (g := fun v => inner ℝ (b i) v) (by simp)
  have hderφ : ∀ i x v, fderiv ℝ (φ i) x v = inner ℝ (b i) (fderiv ℝ F x v) := fun i x v => by
    have h1 : HasFDerivAt (φ i) ((innerSL ℝ (b i)).comp (fderiv ℝ F x)) x := by
      rw [hφeq]
      exact (innerSL ℝ (b i)).hasFDerivAt.comp x ((hF.differentiable one_ne_zero x).hasFDerivAt)
    rw [h1.fderiv]
    simp [innerSL_apply_apply]
  have hA : ∀ i, Integrable (fun x => ramp Ω ε x * fderiv ℝ (φ i) x (b i)) μ := fun i => by
    refine Continuous.integrable_of_hasCompactSupport ((continuous_ramp Ω ε).mul
      (((hφ i).continuous_fderiv one_ne_zero).clm_apply continuous_const)) ?_
    exact ((hφc i).fderiv_apply ℝ (b i)).mul_left
  have hB : ∀ i, Integrable (fun x => fderiv ℝ (ramp Ω ε) x (b i) * φ i x) μ := fun i => by
    refine ((hφ i).continuous.integrable_of_hasCompactSupport (hφc i)).bdd_mul
      (measurable_fderiv_apply_const ℝ (ramp Ω ε) (b i)).aestronglyMeasurable
      (c := (Real.toNNReal ε⁻¹ : ℝ)) (ae_of_all _ fun x => ?_)
    calc ‖fderiv ℝ (ramp Ω ε) x (b i)‖ ≤ ‖fderiv ℝ (ramp Ω ε) x‖ * ‖b i‖ :=
          (fderiv ℝ (ramp Ω ε) x).le_opNorm _
      _ ≤ (Real.toNNReal ε⁻¹ : ℝ) * 1 := by
          rw [b.norm_eq_one]
          exact mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) zero_le_one
      _ = _ := mul_one _
  have e1 : ∫ x, ramp Ω ε x * divergence F x ∂μ =
      ∑ i, ∫ x, ramp Ω ε x * fderiv ℝ (φ i) x (b i) ∂μ := by
    rw [← integral_finsetSum _ (fun i _ => hA i)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [divergence_eq_sum, Finset.mul_sum, hderφ]
    rfl
  have e2 : ∑ i, ∫ x, fderiv ℝ (ramp Ω ε) x (b i) * φ i x ∂μ =
      ∫ x, fderiv ℝ (ramp Ω ε) x (F x) ∂μ := by
    rw [← integral_finsetSum _ (fun i _ => hB i)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    conv_rhs => rw [← b.sum_repr' (F x)]
    simp [map_sum, map_smul, hφdef, mul_comm]
  have e3 : ∫ x, fderiv ℝ (ramp Ω ε) x (F x) ∂μ =
      ε⁻¹ * ∫ x in innerStrip Ω ε, inner ℝ (gradient (signedDist Ω) x) (F x) ∂μ := by
    rw [← integral_const_mul, ← integral_indicator (isOpen_innerStrip Ω ε).measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    rw [fderiv_ramp_apply h hε hεδ]
    by_cases hx : x ∈ innerStrip Ω ε <;> simp [hx]
  have e4 : ∀ i, ∫ x, ramp Ω ε x * fderiv ℝ (φ i) x (b i) ∂μ =
      -∫ x, fderiv ℝ (ramp Ω ε) x (b i) * φ i x ∂μ := fun i =>
    AnalysisBase.Sobolev.OpenWeak.integral_mul_fderiv_of_lipschitzWith (μ := μ) hL (hφ i)
      (hφc i) (b i)
  rw [e1, ← e3, ← e2]
  simp_rw [e4]
  rw [Finset.sum_neg_distrib, neg_neg]

/-- **Ramp identity.**  For `0 < ε ≤ δ` and a `C¹` field `F`,
`ε⁻¹ ∫_{S_ε} ⟪∇d, F⟫ = -∫_Ω ramp_ε div F`. -/
theorem ramp_identity (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) {ε : ℝ} (hε : 0 < ε)
    (hεδ : ε ≤ δ) {F : E → E} (hF : ContDiff ℝ 1 F) :
    ε⁻¹ * ∫ x in innerStrip Ω ε, inner ℝ (gradient (signedDist Ω) x) (F x) ∂μ =
      -∫ x in Ω, ramp Ω ε x * divergence F x ∂μ := by
  obtain ⟨χ, hχ, hχc, -, hχ1⟩ := exists_cutoff_one hbdd.isCompact_closure isOpen_univ
    (subset_univ _)
  have hF' : ContDiff ℝ 1 (fun x => χ x • F x) :=
    (hχ.of_le (by exact_mod_cast le_top)).smul hF
  have hc' : HasCompactSupport (fun x => χ x • F x) := hχc.smul_right
  have key := ramp_identity_of_hasCompactSupport (μ := μ) h hε hεδ hF' hc'
  have hS : ∫ x in innerStrip Ω ε, inner ℝ (gradient (signedDist Ω) x) (χ x • F x) ∂μ =
      ∫ x in innerStrip Ω ε, inner ℝ (gradient (signedDist Ω) x) (F x) ∂μ := by
    refine setIntegral_congr_fun (isOpen_innerStrip Ω ε).measurableSet fun x hx => ?_
    have hxΩ : x ∈ Ω := (signedDist_pos_iff h.isOpen_domain h.frontier_nonempty).1 hx.1
    simp only [hχ1 x (subset_closure hxΩ), one_smul]
  rw [hS] at key
  have hz : ∀ x ∉ Ω, ramp Ω ε x * divergence (fun y : E => χ y • F y) x = 0 := fun x hx => by
    rw [ramp_eq_zero_of_notMem h hε hx, zero_mul]
  have hI := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) hz
  have hII : ∫ x in Ω, ramp Ω ε x * divergence (fun y : E => χ y • F y) x ∂μ =
      ∫ x in Ω, ramp Ω ε x * divergence F x ∂μ := by
    refine setIntegral_congr_fun h.isOpen_domain.measurableSet fun x hx => ?_
    have hev : (fun y : E => χ y • F y) =ᶠ[𝓝 x] (F : E → E) :=
      Filter.eventuallyEq_of_mem (h.isOpen_domain.mem_nhds hx) fun y hy => by
        simp only [hχ1 y (subset_closure hy), one_smul]
    simp only [divergence, hev.fderiv_eq]
  rw [key, ← hI, hII]

/-- As `ε → 0⁺`, `ε⁻¹ ∫_{S_ε} ⟪∇d, F⟫ → -∫_Ω div F`. -/
theorem tendsto_strip_integral_div (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    {F : E → E} (hF : ContDiff ℝ 1 F) :
    Tendsto (fun ε : ℝ => ε⁻¹ * ∫ x in innerStrip Ω ε,
        inner ℝ (gradient (signedDist Ω) x) (F x) ∂μ)
      (𝓝[>] 0) (𝓝 (-∫ x in Ω, divergence F x ∂μ)) := by
  have hev : (fun ε : ℝ => ε⁻¹ * ∫ x in innerStrip Ω ε,
        inner ℝ (gradient (signedDist Ω) x) (F x) ∂μ) =ᶠ[𝓝[>] 0]
      fun ε => -∫ x in Ω, ramp Ω ε x * divergence F x ∂μ := by
    filter_upwards [Ioc_mem_nhdsGT h.delta_pos] with ε hε
    exact ramp_identity h hbdd hε.1 hε.2 hF
  refine Tendsto.congr' hev.symm (Tendsto.neg ?_)
  have hint : IntegrableOn (fun x => ‖divergence F x‖) Ω μ :=
    (((continuous_divergence hF).norm.continuousOn.integrableOn_compact
      hbdd.isCompact_closure)).mono_set subset_closure
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖divergence F x‖) ?_ ?_ hint ?_
  · exact Eventually.of_forall fun ε =>
      ((continuous_ramp Ω ε).mul (continuous_divergence hF)).aestronglyMeasurable
  · refine Eventually.of_forall fun ε => ae_of_all _ fun x => ?_
    rw [norm_mul]
    have : ‖ramp Ω ε x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (ramp_nonneg Ω ε x)]; exact ramp_le_one Ω ε x
    exact mul_le_of_le_one_left (norm_nonneg _) this
  · refine ae_restrict_of_forall_mem h.isOpen_domain.measurableSet fun x hx => ?_
    have hpos : 0 < signedDist Ω x := (signedDist_pos_iff h.isOpen_domain h.frontier_nonempty).2 hx
    have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), divergence F x = ramp Ω ε x * divergence F x := by
      filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
      rw [ramp_eq_one hε.1 hε.2.le, one_mul]
    exact tendsto_const_nhds.congr' this

end Measure

end Collar

end

end AnalysisBase.Domains
