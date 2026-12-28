/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.SignedIntegral
import AnalysisBase.BoundedVariation.DeformationDuality
import AnalysisBase.Lp.Mollification

/-!
# Tools for the trace of a function with a measure as directional derivative

Preparations for Lemma 1.1 of Temam and Strang, *Functions of bounded deformation*, Arch. Rational
Mech. Anal. 75 (1980), in one Lipschitz chart.

* `traceRamp δ`: the smooth ramp `t ↦ θ(2t/δ - 1)` from `0` (for `t ≤ δ/2`) to `1` (for
  `t ≥ δ`), with `θ = Real.smoothTransition`; its derivative is the smooth kernel of the strip
  average along the graph.
* `exists_smooth_uniform_approx`: a Lipschitz function is a uniform limit of smooth functions.
* `exists_smooth_dual_real`: duality of `L¹` with smooth functions of modulus at most `1`, for real
  functions.
* `exists_integrable_tendsto_of_cauchy`: a family in `L¹` that is Cauchy along `δ → 0⁺` converges
  to an integrable function.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff Convolution

namespace AnalysisBase.BoundedVariation

noncomputable section

/-! ### The ramp -/

/-- The smooth ramp of width `δ`: `0` for `t ≤ δ/2` and `1` for `t ≥ δ`. -/
def traceRamp (δ t : ℝ) : ℝ := Real.smoothTransition (2 * t / δ - 1)

theorem contDiff_traceRamp {δ : ℝ} : ContDiff ℝ ∞ (traceRamp δ) :=
  Real.smoothTransition.contDiff.comp
    ((((contDiff_const.mul contDiff_id).div_const δ)).sub contDiff_const)

theorem traceRamp_of_le {δ t : ℝ} (hδ : 0 < δ) (h : t ≤ δ / 2) : traceRamp δ t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have : 2 * t / δ ≤ 1 := by rw [div_le_one hδ]; linarith
  linarith

theorem traceRamp_of_ge {δ t : ℝ} (hδ : 0 < δ) (h : δ ≤ t) : traceRamp δ t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have : 2 ≤ 2 * t / δ := by rw [le_div_iff₀ hδ]; linarith
  linarith

theorem traceRamp_nonneg (δ t : ℝ) : 0 ≤ traceRamp δ t := Real.smoothTransition.nonneg _

theorem traceRamp_le_one (δ t : ℝ) : traceRamp δ t ≤ 1 := Real.smoothTransition.le_one _

theorem abs_traceRamp_le (δ t : ℝ) : |traceRamp δ t| ≤ 1 := by
  rw [abs_of_nonneg (traceRamp_nonneg δ t)]; exact traceRamp_le_one δ t

theorem deriv_traceRamp_eq_zero {δ t : ℝ} (hδ : 0 < δ) (ht : t ∉ Icc (δ / 2) δ) :
    deriv (traceRamp δ) t = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with h | h
  · have : traceRamp δ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with s hs using traceRamp_of_le hδ hs.le
    rw [this.deriv_eq]; simp
  · have : traceRamp δ =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with s hs using traceRamp_of_ge hδ hs.le
    rw [this.deriv_eq]; simp

theorem monotone_traceRamp {δ : ℝ} (hδ : 0 < δ) : Monotone (traceRamp δ) := fun x y hxy =>
  Real.smoothTransition.monotone (by
    have : 2 * x / δ ≤ 2 * y / δ := by gcongr
    linarith)

theorem deriv_traceRamp_nonneg {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 ≤ deriv (traceRamp δ) t :=
  (monotone_traceRamp hδ).deriv_nonneg

/-- A bound for the derivative of the standard smooth transition. -/
theorem exists_bound_deriv_smoothTransition :
    ∃ B : ℝ, ∀ x, |deriv Real.smoothTransition x| ≤ B := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  have hs : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      fun x hx => ?_
    by_contra hx'
    rw [mem_Icc, not_and_or, not_le, not_le] at hx'
    apply hx
    rcases hx' with h | h
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with s hs using
          Real.smoothTransition.zero_of_nonpos hs.le
      rw [this.deriv_eq]; simp
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h] with s hs using
          Real.smoothTransition.one_of_one_le hs.le
      rw [this.deriv_eq]; simp
  obtain ⟨B, hB⟩ := (hc.norm).bounded_above_of_compact_support hs.norm
  exact ⟨B, fun x => by simpa using hB x⟩

/-- The derivative of the ramp of width `δ` is bounded by `C₀ / δ`. -/
theorem exists_bound_deriv_traceRamp :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ δ t : ℝ, 0 < δ → |deriv (traceRamp δ) t| ≤ C₀ / δ := by
  obtain ⟨B, hB⟩ := exists_bound_deriv_smoothTransition
  refine ⟨2 * |B|, by positivity, fun δ t hδ => ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => 2 * t / δ - 1) (2 / δ) t := by
    have := ((hasDerivAt_id t).const_mul 2).div_const δ |>.sub_const 1
    simpa using this
  have h2 := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
    (2 * t / δ - 1)).hasDerivAt.comp t h1
  have : deriv (traceRamp δ) t = deriv Real.smoothTransition (2 * t / δ - 1) * (2 / δ) :=
    h2.deriv
  rw [this, abs_mul, abs_of_pos (by positivity : 0 < 2 / δ)]
  calc |deriv Real.smoothTransition (2 * t / δ - 1)| * (2 / δ) ≤ |B| * (2 / δ) :=
        mul_le_mul_of_nonneg_right ((hB _).trans (le_abs_self B)) (by positivity)
    _ = 2 * |B| / δ := by ring

/-- The ramp has total increase `1`: `∫ ρ_δ' = 1`. -/
theorem integral_deriv_traceRamp {δ : ℝ} (hδ : 0 < δ) :
    ∫ t, deriv (traceRamp δ) t = 1 := by
  have hsupp : ∀ t, t ∉ Ioc 0 δ → deriv (traceRamp δ) t = 0 := fun t ht =>
    deriv_traceRamp_eq_zero hδ fun h => ht ⟨by linarith [h.1], h.2⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le hδ.le,
    intervalIntegral.integral_deriv_eq_sub' (traceRamp δ) rfl
      (fun x _ => ((contDiff_traceRamp (δ := δ)).differentiable (by simp)) x)
      ((contDiff_traceRamp (δ := δ)).continuous_deriv (by simp)).continuousOn,
    traceRamp_of_ge hδ le_rfl, traceRamp_of_le hδ (by linarith)]
  norm_num

/-! ### Smooth uniform approximation of a Lipschitz function -/

variable {d : ℕ}

/-- A Lipschitz function on Euclidean space is a uniform limit of smooth functions. -/
theorem exists_smooth_uniform_approx {g : E d → ℝ} {C : ℝ≥0} (hg : LipschitzWith C g) {ε : ℝ}
    (hε : 0 < ε) : ∃ G : E d → ℝ, ContDiff ℝ ∞ G ∧ ∀ x, |G x - g x| ≤ ε := by
  set r : ℝ := ε / (C + 1) with hr
  have hr0 : 0 < r := div_pos hε (by positivity)
  let φ : ContDiffBump (0 : E d) := ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  have hloc : LocallyIntegrable g volume := hg.continuous.locallyIntegrable
  refine ⟨g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (φ.normed volume), ?_, fun x => ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_right _ hloc φ.contDiff_normed
  · have hCr : (C : ℝ) * r ≤ ε := by
      rw [hr, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [hε, C.coe_nonneg]
    change |(g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (φ.normed volume)) x - g x| ≤ ε
    rw [AnalysisBase.Lp.convolution_lsmul_comm]
    have := φ.dist_normed_convolution_le (μ := volume) (g := g)
      hg.continuous.aestronglyMeasurable (x₀ := x) (ε := C * r) (fun y hy => by
        have h1 := hg.dist_le_mul y x
        have h2 : dist y x < r := hy
        have : (C : ℝ) * dist y x ≤ C * r :=
          mul_le_mul_of_nonneg_left h2.le C.coe_nonneg
        exact h1.trans this)
    simpa [Real.dist_eq] using this.trans hCr

/-! ### Duality of `L¹` with smooth functions -/

/-- **Duality with smooth functions.** If `w` is integrable and vanishes outside `closedBall 0 R`,
there are smooth compactly supported functions `ψₙ`, `|ψₙ| ≤ 1`, with `∫ w ψₙ → ∫ |w|`. -/
theorem exists_smooth_dual_real {w : E d → ℝ} (hw : Integrable w) {R : ℝ}
    (hw0 : ∀ x, R < ‖x‖ → w x = 0) :
    ∃ ψ : ℕ → E d → ℝ, (∀ n, ContDiff ℝ ∞ (ψ n)) ∧ (∀ n, HasCompactSupport (ψ n)) ∧
      (∀ n x, |ψ n x| ≤ 1) ∧
      Tendsto (fun n => ∫ x, w x * ψ n x) atTop (𝓝 (∫ x, |w x|)) := by
  set g : E d → ℝ := fun x => (‖w x‖)⁻¹ * w x with hg
  have hgb : ∀ x, |g x| ≤ 1 := fun x => by
    by_cases h : w x = 0
    · simp [hg, h]
    · have : |g x| = 1 := by
        simp [hg, Real.norm_eq_abs, abs_mul, abs_inv, inv_mul_cancel₀ (abs_ne_zero.2 h)]
      exact this.le
  have hgw : ∀ x, w x * g x = |w x| := fun x => by
    by_cases h : w x = 0
    · simp [hg, h]
    · simp only [hg, Real.norm_eq_abs]
      field_simp
      exact (sq_abs _).symm
  have hgs : support g ⊆ closedBall 0 R := fun x hx => by
    by_contra h
    exact hx (by simp only [hg, hw0 x (by simpa using h)]; simp)
  have hgint : Integrable g := by
    rw [← integrableOn_iff_integrable_of_support_subset hgs]
    refine Measure.integrableOn_of_bounded (M := 1) (measure_closedBall_lt_top).ne
      ?_ (ae_of_all _ fun x => by simpa using hgb x)
    exact (hw.aestronglyMeasurable.norm.aemeasurable.inv.aestronglyMeasurable).mul
      hw.aestronglyMeasurable
  set ρ : ℕ → E d → ℝ := fun n => (mollBump d n).normed volume with hρ
  set ψ : ℕ → E d → ℝ := fun n => ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g with hψ
  have hψd : ∀ n, ContDiff ℝ ∞ (ψ n) := fun n =>
    (mollBump d n).hasCompactSupport_normed.contDiff_convolution_left _
      (mollBump d n).contDiff_normed hgint.locallyIntegrable
  have hψc : ∀ n, HasCompactSupport (ψ n) := fun n =>
    (mollBump d n).hasCompactSupport_normed.convolution _
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hgs)
  have hψn : ∀ n x, |ψ n x| ≤ 1 := fun n x => by
    have hint := (mollBump d n).integrable_normed (μ := volume)
    simp only [hψ, convolution_def]
    calc |∫ t, (ContinuousLinearMap.lsmul ℝ ℝ) (ρ n t) (g (x - t))|
        ≤ ∫ t, ρ n t := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le hint (ae_of_all _ fun t => ?_)
          simp only [ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_eq_abs]
          rw [abs_of_nonneg ((mollBump d n).nonneg_normed t)]
          calc ρ n t * |g (x - t)| ≤ ρ n t * 1 :=
                mul_le_mul_of_nonneg_left (hgb _) ((mollBump d n).nonneg_normed t)
            _ = ρ n t := mul_one _
      _ = 1 := (mollBump d n).integral_normed
  refine ⟨ψ, hψd, hψc, hψn, ?_⟩
  have hconv : ∀ᵐ x ∂(volume : Measure (E d)), Tendsto (fun n => ψ n x) atTop (𝓝 (g x)) := by
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
      (φ := fun n => mollBump d n) ?_ ?_ hgint.locallyIntegrable
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · refine Eventually.of_forall fun n => ?_
      change 1 / ((n : ℝ) + 1) ≤ 2 * (1 / (2 * ((n : ℝ) + 1)))
      rw [show 2 * (1 / (2 * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) by field_simp]
  have hmeas : ∀ n, AEStronglyMeasurable (fun x => w x * ψ n x) volume := fun n =>
    hw.aestronglyMeasurable.mul (hψd n).continuous.aestronglyMeasurable
  have hlim := tendsto_integral_of_dominated_convergence (fun x => |w x|) hmeas hw.abs
    (fun n => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      simpa using mul_le_mul_of_nonneg_left (hψn n x) (abs_nonneg (w x)))
    (hconv.mono fun x hx => (tendsto_const_nhds.mul hx))
  simpa only [hgw] using hlim

/-! ### Cauchy families in `L¹` -/

/-- The distance of two integrable functions in `L¹` is the integral of the absolute difference. -/
theorem dist_toLp_eq {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) :
    dist ((memLp_one_iff_integrable.mpr hf).toLp f) ((memLp_one_iff_integrable.mpr hg).toLp g) =
      ∫ x, |f x - g x| ∂ν := by
  rw [dist_eq_norm, Lp.norm_def]
  have hsub : ((memLp_one_iff_integrable.mpr hf).toLp f -
      (memLp_one_iff_integrable.mpr hg).toLp g : Lp ℝ 1 ν) =ᵐ[ν] f - g := by
    filter_upwards [Lp.coeFn_sub ((memLp_one_iff_integrable.mpr hf).toLp f)
      ((memLp_one_iff_integrable.mpr hg).toLp g),
      MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hf),
      MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hg)] with x hx h1x h2x
    rw [hx]
    change ((memLp_one_iff_integrable.mpr hf).toLp f : α → ℝ) x -
      ((memLp_one_iff_integrable.mpr hg).toLp g : α → ℝ) x = _
    rw [h1x, h2x]
    rfl
  rw [eLpNorm_congr_ae hsub, eLpNorm_one_eq_lintegral_enorm (hf.sub hg).aestronglyMeasurable,
    ← integral_norm_eq_lintegral_enorm (hf.sub hg).aestronglyMeasurable]
  simp [Real.norm_eq_abs]

/-- **Completeness of `L¹` along `δ → 0⁺`.** If integrable functions `F δ` satisfy
`∫ |F δ - F ε| ≤ m δ` for `0 < ε ≤ δ`, where `m δ → 0`, then they converge in `L¹` to an
integrable function. -/
theorem exists_integrable_tendsto_of_cauchy {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {F : ℝ → α → ℝ} (hF : ∀ δ, 0 < δ → Integrable (F δ) ν) {m : ℝ → ℝ}
    (hm : Tendsto m (𝓝[>] 0) (𝓝 0))
    (hdist : ∀ δ ε, 0 < ε → ε ≤ δ → ∫ x, |F δ x - F ε x| ∂ν ≤ m δ) :
    ∃ g : α → ℝ, Integrable g ν ∧ Tendsto (fun δ => ∫ x, |F δ x - g x| ∂ν) (𝓝[>] 0) (𝓝 0) := by
  classical
  let G : ℝ → Lp ℝ 1 ν := fun δ =>
    if h : 0 < δ then (memLp_one_iff_integrable.mpr (hF δ h)).toLp (F δ) else 0
  have hG : ∀ δ (h : 0 < δ), G δ = (memLp_one_iff_integrable.mpr (hF δ h)).toLp (F δ) :=
    fun δ h => dif_pos h
  have hGd : ∀ δ ε, 0 < ε → ε ≤ δ → dist (G δ) (G ε) ≤ m δ := fun δ ε hε hεδ => by
    rw [hG δ (hε.trans_le hεδ), hG ε hε, dist_toLp_eq (hF _ (hε.trans_le hεδ)) (hF _ hε)]
    exact hdist δ ε hε hεδ
  have hcauchy : Cauchy (map G (𝓝[>] (0 : ℝ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), m δ < ε := hm (Iio_mem_nhds hε)
    obtain ⟨δ₀, hδ₀, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
    refine ⟨G '' Ioo 0 δ₀, image_mem_map (Ioo_mem_nhdsGT hδ₀), ?_⟩
    rintro _ ⟨δ₁, h₁, rfl⟩ _ ⟨δ₂, h₂, rfl⟩
    rcases le_total δ₂ δ₁ with h | h
    · exact (hGd δ₁ δ₂ h₂.1 h).trans_lt (hsub h₁)
    · rw [dist_comm]; exact (hGd δ₂ δ₁ h₁.1 h).trans_lt (hsub h₂)
  obtain ⟨g0, hg0⟩ := CompleteSpace.complete hcauchy
  have hg0' : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 g0) := hg0
  have hgi : Integrable (g0 : α → ℝ) ν := L1.integrable_coeFn g0
  refine ⟨g0, hgi, ?_⟩
  refine (tendsto_iff_dist_tendsto_zero.1 hg0').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : 0 < δ := hδ
  have hg0eq : (memLp_one_iff_integrable.mpr hgi).toLp (g0 : α → ℝ) = g0 :=
    Lp.toLp_coeFn g0 (memLp_one_iff_integrable.mpr hgi)
  rw [hG δ hδ', ← dist_toLp_eq (hF δ hδ') hgi, hg0eq]

/-- The mass of the strips `{0 < d ≤ δ}` of a finite measure tends to `0` as `δ → 0⁺`. -/
theorem tendsto_measure_strip {P : Type*} [MeasurableSpace P] (m : Measure P) [IsFiniteMeasure m]
    {d : P → ℝ} (hd : Measurable d) :
    Tendsto (fun δ => m {p | 0 < d p ∧ d p ≤ δ}) (𝓝[>] 0) (𝓝 0) := by
  have hms : ∀ δ : ℝ, MeasurableSet {p | 0 < d p ∧ d p ≤ δ} := fun δ =>
    (measurableSet_lt measurable_const hd).inter (measurableSet_le hd measurable_const)
  have := tendsto_measure_biInter_gt (μ := m) (s := fun δ : ℝ => {p | 0 < d p ∧ d p ≤ δ})
    (a := (0 : ℝ)) (fun r _ => (hms r).nullMeasurableSet)
    (fun i j _ hij p hp => ⟨hp.1, hp.2.trans hij⟩) ⟨1, one_pos, measure_ne_top _ _⟩
  have hempty : (⋂ r > (0 : ℝ), {p | 0 < d p ∧ d p ≤ r}) = ∅ := by
    ext p
    simp only [mem_iInter, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall]
    by_cases hp : 0 < d p
    · exact ⟨d p / 2, half_pos hp, fun h => by linarith [h.2]⟩
    · exact ⟨1, one_pos, fun h => hp h.1⟩
  rw [hempty, measure_empty] at this
  exact this

end

end AnalysisBase.BoundedVariation
