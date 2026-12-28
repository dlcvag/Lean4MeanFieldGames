/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoIntegrationByPartsDeterministic
import AnalysisBase.Stochastic.LinearFilteringInnovationBrownian

/-! # The estimate as an integral against the innovations (Øksendal, Lemma 6.2.7)

Øksendal, *Stochastic Differential Equations*, Section 6.2, Step 4: in the one-dimensional linear
filtering problem, with the Brownian motion `R` of Lemma 6.2.6 (`dR = D⁻¹ dN`), the estimate
`X̂_t = P_{L(Z, t)}(X_t)` is `X̂_t = E[X_t] + ∫_0^t ∂/∂s E[X_t R_s] dR_s` (6.2.15).

`X̂_t` lies in `L(Z, t) = L(N, t) = L(R, t)`, so it is `E[X̂_t] + ∫_0^t g dR` for a deterministic
`g ∈ L²[0, t]` (`AnalysisBase.Stochastic.exists_itoIntegral_of_mem_linearClosedSpan`). As
`X_t - X̂_t` is orthogonal to `L(Z, t)`, `E[X̂_t] = E[X_t]`, and for `s ≤ t`
`E[X_t R_s] = E[X̂_t R_s] = ∫_0^s g(r) dr` by the Itô isometry. By Lebesgue's differentiation
theorem the derivative of `s ↦ E[X_t R_s]` exists and is `g(s)` for almost every `s ≤ t`.

## Main results

* `AnalysisBase.Stochastic.ae_hasDerivAt_of_eq_integral_timeVolume`: Lebesgue's differentiation
  theorem for functions of time given by integrals over `[0, s]`.

In the namespace `AnalysisBase.Stochastic.IsLinearFilteringProblem`:

* `ae_differentiableAt_integral_mul_normalizedInnovation`,
  `memLp_deriv_integral_mul_normalizedInnovation`: `∂/∂s E[X_t R_s]` exists for almost every
  `s ≤ t`, and is square integrable on `[0, t]`.
* `starProjection_state_ae_eq`: Lemma 6.2.7, (6.2.15). -/

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### Lebesgue's differentiation theorem in time -/

/-- The image of `timeVolume 0 t` in `ℝ` is Lebesgue measure on `[0, t]`. (Part of the proof of
`integral_timeVolume_eq_integral_Icc`.) -/
private lemma map_coe_timeVolume_rep (t : ℝ≥0) :
    (timeVolume 0 t).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Icc (0 : ℝ) t) := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Icc (0 : ℝ) t = Icc 0 t := by
    ext s
    simp
  rw [timeVolume, ← hpre, ← he.restrict_map, he.map_comap, NNReal.range_coe,
    Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.2 fun x (hx : x ∈ Icc (0 : ℝ) t) ↦ mem_Ici.2 hx.1]

/-- Restricting `timeVolume 0 T` to `[0, b)`, for `b ≤ T`, gives `timeVolume 0 b`. (The same as the
private `timeVolume_restrict_Iio_obs` of
`AnalysisBase.Stochastic.LinearFilteringObservationSteps`.) -/
private lemma timeVolume_restrict_Iio_rep {b T : ℝ≥0} (hb : b ≤ T) :
    (timeVolume 0 T).restrict (Iio b) = timeVolume 0 b := by
  rw [timeVolume_eq_restrict le_rfl hb, ← Ico_bot, bot_eq_zero]
  exact Measure.restrict_congr_set (Ico_ae_eq_Icc' (timeVolume_singleton 0 T b))

/-- **Lebesgue's differentiation theorem in time**: if `ψ(r) = ∫_0^r g ds` for `0 ≤ r ≤ t`, with `g`
integrable on `[0, t]`, then `ψ` has the derivative `g(s)` at almost every `s ∈ [0, t]`. -/
theorem ae_hasDerivAt_of_eq_integral_timeVolume {g : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hg : Integrable g (timeVolume 0 t)) {ψ : ℝ → ℝ}
    (hψ : ∀ r : ℝ≥0, r ≤ t → ψ r = ∫ s, g s ∂(timeVolume 0 r)) :
    ∀ᵐ s : ℝ≥0 ∂(timeVolume 0 t), HasDerivAt ψ (g s) (s : ℝ) := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  have ht : (0 : ℝ) ≤ t := t.2
  have hGi : IntervalIntegrable (fun y : ℝ ↦ g y.toNNReal) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht, IntegrableOn, ← map_coe_timeVolume_rep,
      he.integrable_map_iff]
    exact hg.congr (ae_of_all _ fun s ↦ by simp)
  have hψ' : ∀ x ∈ Icc (0 : ℝ) t, ψ x = ∫ y in (0 : ℝ)..x, g y.toNNReal := by
    intro x hx
    have h1 : ψ x = ∫ s, g s ∂(timeVolume 0 ⟨x, hx.1⟩) := hψ ⟨x, hx.1⟩ (by exact_mod_cast hx.2)
    have h2 := integral_timeVolume_eq_integral_Icc 0 (⟨x, hx.1⟩ : ℝ≥0) fun y ↦ g y.toNNReal
    simp only [Real.toNNReal_coe, NNReal.coe_zero] at h2
    rw [h1, h2, intervalIntegral.integral_of_le hx.1, integral_Icc_eq_integral_Ioc]
    rfl
  have hae : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) t)), HasDerivAt ψ (g x.toNNReal) x := by
    have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
    have h1 : ∀ᵐ x : ℝ, x ≠ t := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hGi.ae_hasDerivAt_integral, h0, h1] with x hx hx0 hxt hxI
    refine (hx (by rwa [uIcc_of_le ht]) 0 left_mem_uIcc).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne hxI.1 (Ne.symm hx0))
      (lt_of_le_of_ne hxI.2 hxt)] with y hy
    exact hψ' y ⟨hy.1.le, hy.2.le⟩
  rw [← map_coe_timeVolume_rep] at hae
  filter_upwards [ae_of_ae_map he.measurable.aemeasurable hae] with s hs
  simpa using hs

/-! ### Lemma 6.2.7 -/

/-- **The estimate as an integral against `R`, with its density**: in the linear filtering problem,
let `R_t = ∫_0^t D⁻¹ dN` be a Brownian motion for a filtration `ℋ`. Then there is a deterministic
`g ∈ L²[0, t]` with `P_{L(Z, t)}(X_t) = E[X_t] + ∫_0^t g dR` almost surely and
`E[X_t R_r] = ∫_0^r g ds` for `r ≤ t`. -/
private lemma IsLinearFilteringProblem.exists_density_rep {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) {R : ℝ≥0 → Ω → ℝ}
    (hR : ∀ t, R t =ᵐ[P] fun ω ↦ ∫ s, (D s)⁻¹ * G s * (X s ω - Xhat s ω) ∂(timeVolume 0 t) +
      itoIntegral V ℱ P 0 t (fun s _ ↦ (D s)⁻¹ * D s) ω)
    {ℋ : Filtration ℝ≥0 mΩ} (hRℋ : IsFilteredPreBrownianReal R ℋ P) (t : ℝ≥0) {Y : Lp ℝ 2 P}
    (hY : (Y : Ω → ℝ) =ᵐ[P] X t) :
    ∃ g : ℝ≥0 → ℝ, Measurable g ∧ MemLp g 2 (timeVolume 0 t) ∧
      (((linearClosedSpan Z P t).starProjection Y : Ω → ℝ) =ᵐ[P] fun ω ↦ ∫ ω', X t ω' ∂P +
        itoIntegral R ℋ P 0 t (fun s _ ↦ g s) ω) ∧
      ∀ r ≤ t, ∫ ω, X t ω * R r ω ∂P = ∫ s, g s ∂(timeVolume 0 r) := by
  set W : Lp ℝ 2 P := (linearClosedSpan Z P t).starProjection Y with hWdef
  have hspan : linearClosedSpan R P t = linearClosedSpan Z P t :=
    (h.linearClosedSpan_normalizedInnovation_eq hXhat hR t).trans
      (h.linearClosedSpan_innovation_eq hXhat t)
  have hWmem : W ∈ linearClosedSpan Z P t := Submodule.starProjection_apply_mem _ Y
  obtain ⟨g, hgm, hgL, hWg⟩ := exists_itoIntegral_of_mem_linearClosedSpan hRℋ (hspan ▸ hWmem)
  -- `X_t - W` is orthogonal to `L(Z, t)`
  have horth : ∀ {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P), hξ.toLp ξ ∈ linearClosedSpan Z P t →
      ∫ ω, X t ω * ξ ω ∂P = ∫ ω, W ω * ξ ω ∂P := by
    intro ξ hξ hmem
    have h0 := Submodule.inner_left_of_mem_orthogonal hmem
      (Submodule.sub_starProjection_mem_orthogonal (K := linearClosedSpan Z P t) Y)
    rw [inner_sub_left, sub_eq_zero, L2.inner_def, L2.inner_def] at h0
    simp only [Real.inner_apply] at h0
    refine Eq.trans ?_ (h0.trans ?_)
    · refine integral_congr_ae ?_
      filter_upwards [hY, hξ.coeFn_toLp] with ω h1 h2
      rw [h1, h2]
    · refine integral_congr_ae ?_
      filter_upwards [hξ.coeFn_toLp] with ω h2
      rw [h2]
  have hmean : ∫ ω, W ω ∂P = ∫ ω, X t ω ∂P := by
    have h1 := horth (memLp_const (1 : ℝ)) (toLp_const_mem_linearClosedSpan Z t 1)
    simp only [mul_one] at h1
    exact h1.symm
  refine ⟨g, hgm, hgL, ?_, fun r hr ↦ ?_⟩
  · rw [← hmean]
    exact hWg
  -- `E[X_t R_r] = E[W R_r] = ∫_0^r g ds`
  have hRL : MemLp (R r) 2 P := (hRℋ.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  have hRmem : hRL.toLp (R r) ∈ linearClosedSpan Z P t := by
    rw [← hspan]
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span (Or.inr ⟨r, hr, hRL.coeFn_toLp⟩))
  have hIL := Lp.memLp (itoIntegral R ℋ P 0 t (fun s _ ↦ g s))
  have hi1 : Integrable (fun ω ↦ (∫ ω', W ω' ∂P) * R r ω) P :=
    (hRL.integrable one_le_two).const_mul _
  have hi2 : Integrable (fun ω ↦ itoIntegral R ℋ P 0 t (fun s _ ↦ g s) ω * R r ω) P :=
    hIL.integrable_mul hRL
  have hiso : ∫ ω, itoIntegral R ℋ P 0 t (fun s _ ↦ g s) ω * R r ω ∂P =
      ∫ s, g s * (Iio r).indicator 1 s ∂(timeVolume 0 t) := by
    rw [← integral_itoIntegral_mul_itoIntegral_deterministic hRℋ hgm hgL
      (measurable_one.indicator measurableSet_Iio)
      ((memLp_const (1 : ℝ)).indicator measurableSet_Iio.nullMeasurableSet)]
    refine integral_congr_ae ?_
    filter_upwards [itoIntegral_indicator_Iio_one_ae_eq hRℋ hr] with ω hω
    rw [← hω]
  calc ∫ ω, X t ω * R r ω ∂P
      = ∫ ω, W ω * R r ω ∂P := horth hRL hRmem
    _ = ∫ ω, ((∫ ω', W ω' ∂P) * R r ω +
          itoIntegral R ℋ P 0 t (fun s _ ↦ g s) ω * R r ω) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hWg] with ω hω
        rw [hω]
        ring
    _ = ∫ s, g s * (Iio r).indicator 1 s ∂(timeVolume 0 t) := by
        rw [integral_add hi1 hi2, integral_const_mul, hRℋ.integral_eval r, mul_zero, zero_add,
          hiso]
    _ = ∫ s, (Iio r).indicator g s ∂(timeVolume 0 t) := by
        congr 1
        funext s
        by_cases hs : s ∈ Iio r
        · simp [indicator_of_mem hs]
        · simp [indicator_of_notMem hs]
    _ = ∫ s, g s ∂(timeVolume 0 r) := by
        rw [integral_indicator measurableSet_Iio, timeVolume_restrict_Iio_rep hr]

/-- In the linear filtering problem, for the process `R` of (6.2.14), there is a deterministic
`g ∈ L²[0, t]` such that `s ↦ E[X_t R_s]` has the derivative `g(s)` at almost every `s ≤ t`. No
measurability of `R` is needed: it is replaced by a version with continuous paths. -/
private lemma IsLinearFilteringProblem.exists_ae_hasDerivAt_rep {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) {R : ℝ≥0 → Ω → ℝ}
    (hR : ∀ t, R t =ᵐ[P] fun ω ↦ ∫ s, (D s)⁻¹ * G s * (X s ω - Xhat s ω) ∂(timeVolume 0 t) +
      itoIntegral V ℱ P 0 t (fun s _ ↦ (D s)⁻¹ * D s) ω) (t : ℝ≥0) :
    ∃ g : ℝ≥0 → ℝ, MemLp g 2 (timeVolume 0 t) ∧ ∀ᵐ s : ℝ≥0 ∂(timeVolume 0 t),
      HasDerivAt (fun r : ℝ ↦ ∫ ω, X t ω * R r.toNNReal ω ∂P) (g s) (s : ℝ) := by
  obtain ⟨R', hR'm, hR'c, hR'⟩ := h.exists_continuous_normalizedInnovation hXhat
  have hR'sm : ∀ t, StronglyMeasurable (R' t) := fun t ↦
    (hR'm.comp measurable_prodMk_left).stronglyMeasurable
  have hB := isFilteredPreBrownianReal_natural
    (h.isBrownianReal_normalizedInnovation hXhat (ae_of_all _ hR'c) hR').toIsPreBrownianReal hR'sm
  obtain ⟨g, -, hgL, -, hg⟩ := h.exists_density_rep hXhat hR' hB t (h.memLp_state t).coeFn_toLp
  refine ⟨g, hgL, ae_hasDerivAt_of_eq_integral_timeVolume (hgL.integrable one_le_two)
    fun r hr ↦ ?_⟩
  rw [← hg r hr, Real.toNNReal_coe]
  refine integral_congr_ae ?_
  filter_upwards [hR r, hR' r] with ω h1 h2
  rw [h1, h2]

/-- **The derivative in (6.2.15) exists almost everywhere** (Øksendal, Lemma 6.2.7): in the
one-dimensional linear filtering problem, for the process `R` of (6.2.14), the function
`s ↦ E[X_t R_s]` is differentiable at almost every time `s ≤ t`. -/
theorem IsLinearFilteringProblem.ae_differentiableAt_integral_mul_normalizedInnovation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) {Xhat : ℝ≥0 → Ω → ℝ}
    (hXhat : IsFilteringEstimate X Z Xhat P) {R : ℝ≥0 → Ω → ℝ}
    (hR : ∀ t, R t =ᵐ[P] fun ω ↦ ∫ s, (D s)⁻¹ * G s * (X s ω - Xhat s ω) ∂(timeVolume 0 t) +
      itoIntegral V ℱ P 0 t (fun s _ ↦ (D s)⁻¹ * D s) ω) (t : ℝ≥0) :
    ∀ᵐ s : ℝ≥0 ∂(timeVolume 0 t),
      DifferentiableAt ℝ (fun r : ℝ ↦ ∫ ω, X t ω * R r.toNNReal ω ∂P) (s : ℝ) := by
  obtain ⟨g, -, hg⟩ := h.exists_ae_hasDerivAt_rep hXhat hR t
  exact hg.mono fun s hs ↦ hs.differentiableAt

/-- **The derivative in (6.2.15) is square integrable** (Øksendal, Lemma 6.2.7): in the
one-dimensional linear filtering problem, for the process `R` of (6.2.14),
`s ↦ ∂/∂s E[X_t R_s]` is in `L²[0, t]`. -/
theorem IsLinearFilteringProblem.memLp_deriv_integral_mul_normalizedInnovation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) {Xhat : ℝ≥0 → Ω → ℝ}
    (hXhat : IsFilteringEstimate X Z Xhat P) {R : ℝ≥0 → Ω → ℝ}
    (hR : ∀ t, R t =ᵐ[P] fun ω ↦ ∫ s, (D s)⁻¹ * G s * (X s ω - Xhat s ω) ∂(timeVolume 0 t) +
      itoIntegral V ℱ P 0 t (fun s _ ↦ (D s)⁻¹ * D s) ω) (t : ℝ≥0) :
    MemLp (fun s : ℝ≥0 ↦ deriv (fun r : ℝ ↦ ∫ ω, X t ω * R r.toNNReal ω ∂P) s) 2
      (timeVolume 0 t) := by
  obtain ⟨g, hgL, hg⟩ := h.exists_ae_hasDerivAt_rep hXhat hR t
  exact hgL.ae_eq (hg.mono fun s hs ↦ hs.deriv.symm)

/-- **The estimate as an integral against the innovations** (Øksendal, Lemma 6.2.7, (6.2.15)): in
the one-dimensional linear filtering problem, for the process `R` of (6.2.14) and a filtration
`ℋ` for which `R` is a Brownian motion, the estimate `X̂_t = P_{L(Z, t)}(X_t)` is
`X̂_t = E[X_t] + ∫_0^t ∂/∂s E[X_t R_s] dR_s` almost surely, for every `t`. Here `Y` is the class of
`X_t` in `L²(P)`. -/
theorem IsLinearFilteringProblem.starProjection_state_ae_eq {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) {R : ℝ≥0 → Ω → ℝ}
    (hR : ∀ t, R t =ᵐ[P] fun ω ↦ ∫ s, (D s)⁻¹ * G s * (X s ω - Xhat s ω) ∂(timeVolume 0 t) +
      itoIntegral V ℱ P 0 t (fun s _ ↦ (D s)⁻¹ * D s) ω)
    {ℋ : Filtration ℝ≥0 mΩ} (hRℋ : IsFilteredPreBrownianReal R ℋ P) (t : ℝ≥0) {Y : Lp ℝ 2 P}
    (hY : (Y : Ω → ℝ) =ᵐ[P] X t) :
    ((linearClosedSpan Z P t).starProjection Y : Ω → ℝ) =ᵐ[P] fun ω ↦ ∫ ω', X t ω' ∂P +
      itoIntegral R ℋ P 0 t
        (fun s _ ↦ deriv (fun r : ℝ ↦ ∫ ω', X t ω' * R r.toNNReal ω' ∂P) s) ω := by
  obtain ⟨g, -, hgL, hW, hg⟩ := h.exists_density_rep hXhat hR hRℋ t hY
  have hder := ae_hasDerivAt_of_eq_integral_timeVolume (hgL.integrable one_le_two)
    (ψ := fun r : ℝ ↦ ∫ ω', X t ω' * R r.toNNReal ω' ∂P) fun r hr ↦ by
      rw [← hg r hr, Real.toNNReal_coe]
  have hcongr : itoIntegral R ℋ P 0 t (fun s _ ↦ g s) = itoIntegral R ℋ P 0 t
      (fun s _ ↦ deriv (fun r : ℝ ↦ ∫ ω', X t ω' * R r.toNNReal ω' ∂P) s) :=
    itoIntegral_congr_ae ((Measure.quasiMeasurePreserving_fst (μ := timeVolume 0 t)
      (ν := P)).ae_eq_comp (hder.mono fun s hs ↦ hs.deriv.symm))
  rw [← hcongr]
  exact hW

end AnalysisBase.Stochastic
