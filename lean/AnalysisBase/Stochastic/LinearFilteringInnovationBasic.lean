/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.LinearFilteringInnovation
import AnalysisBase.Stochastic.LinearFilteringObservationSpace

/-! # The innovation process: orthogonal increments, variance, span and Gaussian law

Øksendal, *Stochastic Differential Equations*, Lemma 6.2.5 (i), (ii), (iv) and the inclusion
`L(N, t) ⊆ L(Z, t)` of (iii), for the innovation process `N_t = Z_t - ∫_0^t G(s) X̂_s ds`
(`innovation`) of the one-dimensional linear filtering problem, where `X̂` is a jointly
measurable version of the estimate `X̂_s = P_{L(Z, s)}(X_s)` (`IsFilteringEstimate`).

## Main results

* `AnalysisBase.Stochastic.IsLinearFilteringProblem.memLp_innovation`: `N_t ∈ L²(P)`.
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.innovation_mem_linearClosedSpan`:
  `N_t ∈ L(Z, t)`.
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.integral_mul_innovation_sub_eq_zero`:
  `N_t - N_s ⊥ L(Z, s)` for `s ≤ t`.
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.integral_innovation_increment_mul_eq_zero`:
  Lemma 6.2.5 (i).
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.integral_innovation_sq`: Lemma 6.2.5 (ii).
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.linearClosedSpan_innovation_le`:
  `L(N, t) ⊆ L(Z, t)`.
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.isGaussianProcess_innovation`: Lemma 6.2.5
  (iv). -/

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The inner product of `L²(P)` as the integral of a product. (The same as the private lemma of
`AnalysisBase.Stochastic.GaussianSpace`.) -/
private lemma inner_eq_integral_mul_inno (f g : Lp ℝ 2 P) :
    inner ℝ f g = ∫ ω, f ω * g ω ∂P := by
  rw [MeasureTheory.L2.inner_def]
  simp only [Real.inner_apply]

/-- `E[f²] = ‖f‖²` in `L²(P)`. -/
private lemma integral_sq_eq_norm_sq_inno (f : Lp ℝ 2 P) : ∫ ω, f ω ^ 2 ∂P = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_mul_inno]
  simp only [sq]

/-- `L(Y, s) ⊆ L(Y, t)` for `s ≤ t`. -/
private lemma linearClosedSpan_mono_inno (Y : ℝ≥0 → Ω → ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    linearClosedSpan Y P s ≤ linearClosedSpan Y P t :=
  Submodule.topologicalClosure_mono (Submodule.span_mono fun _ hW ↦
    hW.imp_right fun ⟨r, hr, hW⟩ ↦ ⟨r, hr.trans hst, hW⟩)

/-- Almost every time of `timeVolume 0 t` lies in `[0, t]`. (The same as the private
`ae_mem_Icc_timeVolume` of `AnalysisBase.Stochastic.LinearFilteringGaussian`.) -/
private lemma ae_mem_Icc_timeVolume_inno (t : ℝ≥0) : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Icc 0 t :=
  ae_restrict_mem measurableSet_Icc

/-- **The estimate at almost every time**: for almost every `s`, `X̂_s` is square integrable,
`E[X̂_s²] ≤ E[X_s²]`, `E[(X_s - X̂_s)²] ≤ E[X_s²]`, `X̂_s` represents an element of `L(Z, s)`, and
`X_s - X̂_s` is orthogonal to `L(Z, s)`. -/
theorem IsFilteringEstimate.ae_memLp_and_orthogonal {X Z Xhat : ℝ≥0 → Ω → ℝ}
    (hXhat : IsFilteringEstimate X Z Xhat P) (T : ℝ≥0) :
    ∀ᵐ s ∂(timeVolume 0 T), MemLp (Xhat s) 2 P ∧ ∫ ω, Xhat s ω ^ 2 ∂P ≤ ∫ ω, X s ω ^ 2 ∂P ∧
      ∫ ω, (X s ω - Xhat s ω) ^ 2 ∂P ≤ ∫ ω, X s ω ^ 2 ∂P ∧
      (∃ W ∈ linearClosedSpan Z P s, (W : Ω → ℝ) =ᵐ[P] Xhat s) ∧
      ∀ W ∈ linearClosedSpan Z P s, ∫ ω, W ω * (X s ω - Xhat s ω) ∂P = 0 := by
  filter_upwards [hXhat.ae_eq_starProjection T] with s ⟨Y, hYX, hPY⟩
  refine ⟨(Lp.memLp _).ae_eq hPY, ?_, ?_, ⟨(linearClosedSpan Z P s).starProjection Y,
    (linearClosedSpan Z P s).starProjection_apply_mem Y, hPY⟩, fun W hW ↦ ?_⟩
  · calc ∫ ω, Xhat s ω ^ 2 ∂P
        = ∫ ω, ((linearClosedSpan Z P s).starProjection Y : Ω → ℝ) ω ^ 2 ∂P :=
          integral_congr_ae (hPY.mono fun ω hω ↦ by simp only [hω])
      _ = ‖(linearClosedSpan Z P s).starProjection Y‖ ^ 2 := integral_sq_eq_norm_sq_inno _
      _ ≤ ‖Y‖ ^ 2 := by
          gcongr
          exact (linearClosedSpan Z P s).norm_starProjection_apply_le Y
      _ = ∫ ω, X s ω ^ 2 ∂P := by
          rw [← integral_sq_eq_norm_sq_inno]
          exact integral_congr_ae (hYX.mono fun ω hω ↦ by simp only [hω])
  · calc ∫ ω, (X s ω - Xhat s ω) ^ 2 ∂P
        = ∫ ω, ((Y - (linearClosedSpan Z P s).starProjection Y : Lp ℝ 2 P) : Ω → ℝ) ω ^ 2 ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub Y ((linearClosedSpan Z P s).starProjection Y), hYX, hPY]
            with ω h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
      _ = ‖Y - (linearClosedSpan Z P s).starProjection Y‖ ^ 2 := integral_sq_eq_norm_sq_inno _
      _ ≤ ‖Y‖ ^ 2 := by
          have h := Submodule.norm_sq_eq_add_norm_sq_starProjection Y (linearClosedSpan Z P s)
          rw [Submodule.starProjection_orthogonal_val] at h
          nlinarith [sq_nonneg ‖(linearClosedSpan Z P s).starProjection Y‖]
      _ = ∫ ω, X s ω ^ 2 ∂P := by
          rw [← integral_sq_eq_norm_sq_inno]
          exact integral_congr_ae (hYX.mono fun ω hω ↦ by simp only [hω])
  · have h0 := Submodule.starProjection_inner_eq_zero (K := linearClosedSpan Z P s) Y W hW
    rw [inner_eq_integral_mul_inno] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub Y ((linearClosedSpan Z P s).starProjection Y), hYX, hPY]
      with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, mul_comm]

end Helpers

/-- **A version of the estimate is square integrable on `[0, T] × Ω`**: in the one-dimensional
linear filtering problem, `‖X̂_s‖_{L²(P)} ≤ ‖X_s‖_{L²(P)}` for almost every `s`, and `E[X_s²]` is
bounded on `[0, T]`. -/
theorem IsLinearFilteringProblem.memLp_uncurry_estimate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) (T : ℝ≥0) :
    MemLp (Function.uncurry Xhat) 2 ((timeVolume 0 T).prod P) := by
  have hm : Measurable (Function.uncurry Xhat) := hXhat.measurable
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ sq_nonneg _)]
  have hX := h.memLp_uncurry_state T
  have hX2 : ∫⁻ z, ENNReal.ofReal (Function.uncurry X z ^ 2) ∂((timeVolume 0 T).prod P) < ∞ := by
    have hi := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).1 hX
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt ?_ hX2
  rw [lintegral_prod _ (hm.pow_const 2).ennreal_ofReal.aemeasurable,
    lintegral_prod _ (h.system.measurable.pow_const 2).ennreal_ofReal.aemeasurable]
  simp only [Function.uncurry_apply_pair]
  refine lintegral_mono_ae ?_
  filter_upwards [hXhat.ae_memLp_and_orthogonal T] with s hs
  obtain ⟨hXs, hle, -⟩ := hs
  rw [← ofReal_integral_eq_lintegral_ofReal hXs.integrable_sq
      (ae_of_all _ fun ω ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (h.memLp_state s).integrable_sq
      (ae_of_all _ fun ω ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle

/-- **The innovation process is square integrable**: in the one-dimensional linear filtering
problem, `N_t = Z_t - ∫_0^t G(s) X̂_s ds` is in `L²(P)` for every `t`. -/
theorem IsLinearFilteringProblem.memLp_innovation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) (t : ℝ≥0) :
    MemLp (innovation Z Xhat G t) 2 P := by
  obtain ⟨M, hM⟩ := h.bounded t
  exact (h.memLp_observation t).sub (memLp_integral_mul_timeVolume hXhat.measurable
    (h.memLp_uncurry_estimate hXhat t) h.measurable_G fun r hr ↦ (hM r hr).2.2.1)

/-- **The innovation lies in the observations' span**: in the one-dimensional linear filtering
problem, the class of `N_t` in `L²(P)` lies in `L(Z, t)`. -/
theorem IsLinearFilteringProblem.innovation_mem_linearClosedSpan {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) (t : ℝ≥0) :
    (h.memLp_innovation hXhat t).toLp (innovation Z Xhat G t) ∈ linearClosedSpan Z P t := by
  obtain ⟨M, hM⟩ := h.bounded t
  refine mem_topologicalClosure_span_iff.2 fun ξ hξ ↦ ?_
  have hJ := integral_mul_integral_timeVolume (Lp.memLp ξ) (h.memLp_uncurry_estimate hXhat t)
    h.measurable_G (fun r hr ↦ (hM r hr).2.2.1)
  have hZ : ∫ ω, ξ ω * Z t ω ∂P = 0 := by
    rw [← hξ _ (Or.inr ⟨t, le_rfl, (h.memLp_observation t).coeFn_toLp⟩)]
    exact integral_congr_ae ((h.memLp_observation t).coeFn_toLp.mono fun ω hω ↦ by
      simp only [hω])
  calc ∫ ω, ξ ω * ((h.memLp_innovation hXhat t).toLp (innovation Z Xhat G t) : Ω → ℝ) ω ∂P
      = ∫ ω, (ξ ω * Z t ω - ξ ω * ∫ r, G r * Xhat r ω ∂(timeVolume 0 t)) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [(h.memLp_innovation hXhat t).coeFn_toLp] with ω hω
        rw [hω, innovation, mul_sub]
    _ = 0 - ∫ r, G r * ∫ ω, ξ ω * Xhat r ω ∂P ∂(timeVolume 0 t) := by
        have hi : Integrable (fun ω ↦ ξ ω * Z t ω) P :=
          (Lp.memLp ξ).integrable_mul (h.memLp_observation t)
        rw [integral_sub hi hJ.1, hZ, hJ.2]
    _ = 0 := by
        rw [zero_sub, neg_eq_zero]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hXhat.ae_memLp_and_orthogonal t, ae_mem_Icc_timeVolume_inno t] with r hr hrt
        obtain ⟨-, -, -, ⟨W, hW, hWX⟩, -⟩ := hr
        have h0 := mem_topologicalClosure_span_iff.1 (linearClosedSpan_mono_inno Z hrt.2 hW) ξ hξ
        have hcongr : (fun ω ↦ ξ ω * W ω) =ᵐ[P] fun ω ↦ ξ ω * Xhat r ω :=
          hWX.mono fun ω hω ↦ by simp only [hω]
        rw [← integral_congr_ae hcongr, h0, mul_zero]
        rfl

/-! ### The increments of the innovation

For `s ≤ t`, `N_t - N_s = ∫_0^t 1_{(s, ∞)} G (X - X̂) dr + (∫_0^t D dV - ∫_0^s D dV)` almost
surely. Against `Y ∈ L(Z, s)`, the noise part has mean zero, since `Y` is `ℱ_s`-measurable up to a
null set and the indefinite Itô integral is a martingale (`condExp_itoIntegral`), and the drift
part has mean `∫_s^t G(r) E[Y (X_r - X̂_r)] dr = 0` by Fubini's theorem, since
`Y ∈ L(Z, s) ⊆ L(Z, r)` and `X_r - X̂_r ⊥ L(Z, r)` for almost every `r`. -/

section Helpers2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- `∫_0^t f - ∫_0^s f = ∫_0^t 1_{(s, ∞)} f` for `s ≤ t` and `f` integrable on `[0, t]`. -/
theorem integral_timeVolume_sub_integral_timeVolume {f : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hf : Integrable f (timeVolume 0 t)) :
    ∫ r, f r ∂(timeVolume 0 t) - ∫ r, f r ∂(timeVolume 0 s) =
      ∫ r, (Ioi s).indicator f r ∂(timeVolume 0 t) := by
  have hs : timeVolume 0 s = (timeVolume 0 t).restrict (Iic s) := by
    rw [timeVolume_eq_restrict le_rfl hst]
    congr 1
    ext r
    simp
  rw [hs, integral_indicator measurableSet_Ioi, ← integral_add_compl measurableSet_Iic hf,
    compl_Iic]
  ring

/-- For `Y` square integrable on `[0, t] × Ω` and `H` measurable and bounded on `[0, t]`, almost
every path `r ↦ H(r) Y_r(ω)` is integrable on `[0, t]`. -/
theorem ae_integrable_mul_timeVolume [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hY : MemLp (Function.uncurry Y) 2 ((timeVolume 0 t).prod P)) {H : ℝ≥0 → ℝ}
    (hH : Measurable H) {M : ℝ} (hHM : ∀ r ≤ t, |H r| ≤ M) :
    ∀ᵐ ω ∂P, Integrable (fun r ↦ H r * Y r ω) (timeVolume 0 t) := by
  filter_upwards [(hY.integrable one_le_two).prod_left_ae] with ω hω
  refine hω.bdd_mul (c := M) hH.aestronglyMeasurable ?_
  filter_upwards [ae_mem_Icc_timeVolume_inno t] with r hr
  rw [Real.norm_eq_abs]
  exact hHM r hr.2

/-- `|1_{(s, ∞)} H| ≤ M` on `[0, t]` if `|H| ≤ M` there. -/
private lemma abs_indicator_Ioi_le_inno {H : ℝ≥0 → ℝ} {s t : ℝ≥0} {M : ℝ}
    (hHM : ∀ r ≤ t, |H r| ≤ M) : ∀ r ≤ t, |(Ioi s).indicator H r| ≤ M := fun r hr ↦ by
  rw [Set.indicator_apply]
  split_ifs
  · exact hHM r hr
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hHM r hr)

/-- **The closed span of an adapted process is measurable for the past**: if `Y` is adapted to
`ℱ`, every element of `L(Y, s)` is almost everywhere equal to an `ℱ_s`-measurable function. -/
theorem aestronglyMeasurable_of_mem_linearClosedSpan {ℱ : Filtration ℝ≥0 mΩ}
    {Y : ℝ≥0 → Ω → ℝ} (hY : Adapted ℱ Y) {s : ℝ≥0} {W : Lp ℝ 2 P}
    (hW : W ∈ linearClosedSpan Y P s) : AEStronglyMeasurable[ℱ s] W P := by
  have hle : linearClosedSpan Y P s ≤ lpMeas ℝ ℝ (ℱ s) 2 P := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (isClosed_aestronglyMeasurable (ℱ.le s))
    rintro W (hW | ⟨r, hr, hW⟩)
    · exact mem_lpMeas_iff_aestronglyMeasurable.2 ⟨fun _ ↦ 1, stronglyMeasurable_const, hW⟩
    · exact mem_lpMeas_iff_aestronglyMeasurable.2
        ⟨Y r, ((hY r).mono (ℱ.mono hr) le_rfl).stronglyMeasurable, hW⟩
  exact mem_lpMeas_iff_aestronglyMeasurable.1 (hle hW)

/-- If `Y ∈ L²(P)` is `m`-measurable up to a null set and `E[f | m] = 0` for `f ∈ L²(P)`, then
`E[Y f] = 0`. -/
theorem integral_mul_eq_zero_of_condExp_eq_zero [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Y f : Ω → ℝ} (hYm : AEStronglyMeasurable[m] Y P)
    (hY : MemLp Y 2 P) (hf : MemLp f 2 P) (hcond : P[f | m] =ᵐ[P] 0) :
    ∫ ω, Y ω * f ω ∂P = 0 := by
  have hYf : Integrable (Y * f) P := hY.integrable_mul hf
  calc ∫ ω, Y ω * f ω ∂P = ∫ ω, (P[Y * f | m]) ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, (Y * P[f | m]) ω ∂P :=
        integral_congr_ae (condExp_mul_of_aestronglyMeasurable_left hYm hYf
          (hf.integrable one_le_two))
    _ = 0 := integral_eq_zero_of_ae (hcond.mono fun ω hω ↦ by simp [hω])

end Helpers2

/-- A measurable function bounded on `[0, t]` is in `L²[0, t]`. (The same as the private
`memLp_two_timeVolume_of_le` of `AnalysisBase.Stochastic.LinearFilteringGaussian`.) -/
private lemma memLp_two_timeVolume_of_le_inno {H : ℝ≥0 → ℝ} (hH : Measurable H) {t : ℝ≥0}
    {M : ℝ} (hHM : ∀ s ≤ t, |H s| ≤ M) : MemLp H 2 (timeVolume 0 t) :=
  MemLp.of_bound hH.aestronglyMeasurable M (by
    filter_upwards [ae_mem_Icc_timeVolume_inno t] with s hs
    rw [Real.norm_eq_abs]
    exact hHM s hs.2)

/-- In the linear filtering problem, the deterministic integrand `(r, ω) ↦ D(r)` is in `V(0, t)`
for every `t`. -/
private lemma IsLinearFilteringProblem.memV_D_inno {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (t : ℝ≥0) :
    Measurable (Function.uncurry fun r (_ : Ω) ↦ D r) ∧ Adapted ℱ (fun r (_ : Ω) ↦ D r) ∧
      MemLp (Function.uncurry fun r (_ : Ω) ↦ D r) 2 ((timeVolume 0 t).prod P) := by
  obtain ⟨M, hM⟩ := h.bounded t
  exact ⟨h.measurable_D.comp measurable_fst, fun _ ↦ measurable_const,
    (memLp_two_timeVolume_of_le_inno h.measurable_D fun r hr ↦
      (hM r hr).2.2.2).comp_measurePreserving measurePreserving_fst⟩

/-- **The observation equation**: in the linear filtering problem,
`Z_t = ∫_0^t G X ds + ∫_0^t D dV` almost surely. -/
theorem IsLinearFilteringProblem.observation_ae_eq {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    (t : ℝ≥0) :
    Z t =ᵐ[P] fun ω ↦ ∫ r, G r * X r ω ∂(timeVolume 0 t) +
      itoIntegral V ℱ P 0 t (fun r _ ↦ D r) ω := by
  obtain ⟨hm, ha, hD⟩ := h.memV_D_inno t
  have hae := itoIntegralW_ae_eq_itoIntegral h.isFilteredPreBrownianReal_V (zero_le) hm ha hD
  filter_upwards [h.observation.ae_eq t, hae] with ω hω h2
  rw [hω, h.observation_zero, zero_add, h2]

/-- **The noise increments have conditional mean zero**: in the linear filtering problem, for
`s ≤ t`, `E[∫_0^t D dV - ∫_0^s D dV | ℱ_s] = 0`. -/
private lemma IsLinearFilteringProblem.condExp_noise_sub_inno {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[⇑(itoIntegral V ℱ P 0 t (fun r _ ↦ D r)) - ⇑(itoIntegral V ℱ P 0 s (fun r _ ↦ D r)) | ℱ s]
      =ᵐ[P] 0 := by
  obtain ⟨hm, ha, hD⟩ := h.memV_D_inno t
  obtain ⟨-, -, hDs⟩ := h.memV_D_inno s
  have hV := h.isFilteredPreBrownianReal_V
  filter_upwards [condExp_sub ((Lp.memLp (itoIntegral V ℱ P 0 t (fun r _ ↦ D r))).integrable
      one_le_two) ((Lp.memLp (itoIntegral V ℱ P 0 s (fun r _ ↦ D r))).integrable one_le_two)
      (ℱ s), condExp_itoIntegral hV hm ha hst hD, condExp_itoIntegral hV hm ha le_rfl hDs]
    with ω h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, sub_self, Pi.zero_apply]

/-- **The noise increments are orthogonal to the past**: in the linear filtering problem, for
`s ≤ t` and `Y ∈ L²(P)` measurable for `ℱ_s` up to a null set,
`E[Y (∫_0^t D dV - ∫_0^s D dV)] = 0`. -/
private lemma IsLinearFilteringProblem.integral_mul_noise_sub_inno {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) {Y : Ω → ℝ} (hYm : AEStronglyMeasurable[ℱ s] Y P)
    (hY : MemLp Y 2 P) :
    ∫ ω, Y ω * (itoIntegral V ℱ P 0 t (fun r _ ↦ D r) ω -
      itoIntegral V ℱ P 0 s (fun r _ ↦ D r) ω) ∂P = 0 :=
  integral_mul_eq_zero_of_condExp_eq_zero (ℱ.le s) hYm hY
    ((Lp.memLp _).sub (Lp.memLp _)) (h.condExp_noise_sub_inno hst)

/-- **The increments of the innovation**: in the linear filtering problem, for `s ≤ t`,
`N_t - N_s = ∫_0^t 1_{(s, ∞)} G (X - X̂) dr + (∫_0^t D dV - ∫_0^s D dV)` almost surely. -/
private lemma IsLinearFilteringProblem.innovation_sub_ae_eq_inno {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) {s t : ℝ≥0} (hst : s ≤ t) :
    (fun ω ↦ innovation Z Xhat G t ω - innovation Z Xhat G s ω) =ᵐ[P] fun ω ↦
      ∫ r, (Ioi s).indicator G r * (X r ω - Xhat r ω) ∂(timeVolume 0 t) +
        (itoIntegral V ℱ P 0 t (fun r _ ↦ D r) ω - itoIntegral V ℱ P 0 s (fun r _ ↦ D r) ω) := by
  obtain ⟨M, hM⟩ := h.bounded t
  have hGM : ∀ r ≤ t, |G r| ≤ M := fun r hr ↦ (hM r hr).2.2.1
  have hKm : Measurable ((Ioi s).indicator G) := h.measurable_G.indicator measurableSet_Ioi
  have hKM := abs_indicator_Ioi_le_inno (s := s) hGM
  have hX := h.memLp_uncurry_state t
  have hXh := h.memLp_uncurry_estimate hXhat t
  filter_upwards [h.observation_ae_eq t, h.observation_ae_eq s,
    ae_integrable_mul_timeVolume hX h.measurable_G hGM,
    ae_integrable_mul_timeVolume hXh h.measurable_G hGM,
    ae_integrable_mul_timeVolume hX hKm hKM, ae_integrable_mul_timeVolume hXh hKm hKM]
    with ω hZt hZs h1 h2 h3 h4
  have e1 := integral_timeVolume_sub_integral_timeVolume hst h1
  have e2 := integral_timeVolume_sub_integral_timeVolume hst h2
  simp only [Set.indicator_mul_left] at e1 e2
  have e3 : ∫ r, (Ioi s).indicator G r * (X r ω - Xhat r ω) ∂(timeVolume 0 t) =
      ∫ r, (Ioi s).indicator G r * X r ω ∂(timeVolume 0 t) -
        ∫ r, (Ioi s).indicator G r * Xhat r ω ∂(timeVolume 0 t) := by
    rw [← integral_sub h3 h4]
    congr 1
    funext r
    ring
  simp only [innovation]
  linarith [e1, e2, e3, hZt, hZs]

/-- **The increments of the innovation are orthogonal to the past observations**: in the
one-dimensional linear filtering problem, for `s ≤ t` and `Y ∈ L(Z, s)`,
`E[Y (N_t - N_s)] = 0`. -/
theorem IsLinearFilteringProblem.integral_mul_innovation_sub_eq_zero {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) {s t : ℝ≥0} (hst : s ≤ t)
    {Y : Lp ℝ 2 P} (hY : Y ∈ linearClosedSpan Z P s) :
    ∫ ω, Y ω * (innovation Z Xhat G t ω - innovation Z Xhat G s ω) ∂P = 0 := by
  obtain ⟨M, hM⟩ := h.bounded t
  have hKm : Measurable ((Ioi s).indicator G) := h.measurable_G.indicator measurableSet_Ioi
  have hKM := abs_indicator_Ioi_le_inno (s := s) fun r hr ↦ (hM r hr).2.2.1
  have he : MemLp (Function.uncurry fun r ω ↦ X r ω - Xhat r ω) 2 ((timeVolume 0 t).prod P) :=
    (h.memLp_uncurry_state t).sub (h.memLp_uncurry_estimate hXhat t)
  obtain ⟨hAi, hA⟩ := integral_mul_integral_timeVolume (Lp.memLp Y) he hKm hKM
  have hB := h.integral_mul_noise_sub_inno hst
    (aestronglyMeasurable_of_mem_linearClosedSpan h.observation.adapted hY) (Lp.memLp Y)
  have hBi : Integrable (fun ω ↦ Y ω * (itoIntegral V ℱ P 0 t (fun r _ ↦ D r) ω -
      itoIntegral V ℱ P 0 s (fun r _ ↦ D r) ω)) P :=
    (Lp.memLp Y).integrable_mul ((Lp.memLp _).sub (Lp.memLp _))
  calc ∫ ω, Y ω * (innovation Z Xhat G t ω - innovation Z Xhat G s ω) ∂P
      = ∫ ω, (Y ω * ∫ r, (Ioi s).indicator G r * (X r ω - Xhat r ω) ∂(timeVolume 0 t) +
          Y ω * (itoIntegral V ℱ P 0 t (fun r _ ↦ D r) ω -
            itoIntegral V ℱ P 0 s (fun r _ ↦ D r) ω)) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [h.innovation_sub_ae_eq_inno hXhat hst] with ω hω
        rw [hω, mul_add]
    _ = ∫ r, (Ioi s).indicator G r * ∫ ω, Y ω * (X r ω - Xhat r ω) ∂P ∂(timeVolume 0 t) + 0 := by
        rw [integral_add hAi hBi, hA, hB]
    _ = 0 := by
        rw [add_zero]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hXhat.ae_memLp_and_orthogonal t] with r hr
        obtain ⟨-, -, -, -, horth⟩ := hr
        by_cases hsr : s < r
        · rw [horth Y (linearClosedSpan_mono_inno Z hsr.le hY), mul_zero]
          rfl
        · rw [Set.indicator_of_notMem (by simpa using hsr), zero_mul]
          rfl

/-- **The innovation process has orthogonal increments** (Øksendal, Lemma 6.2.5 (i)): in the
one-dimensional linear filtering problem, `E[(N_{t₁} - N_{s₁})(N_{t₂} - N_{s₂})] = 0` for
non-overlapping intervals `[s₁, t₁]` and `[s₂, t₂]`. -/
theorem IsLinearFilteringProblem.integral_innovation_increment_mul_eq_zero {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) {s₁ t₁ s₂ t₂ : ℝ≥0}
    (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂) (hdisj : t₁ ≤ s₂ ∨ t₂ ≤ s₁) :
    ∫ ω, (innovation Z Xhat G t₁ ω - innovation Z Xhat G s₁ ω) *
      (innovation Z Xhat G t₂ ω - innovation Z Xhat G s₂ ω) ∂P = 0 := by
  have key : ∀ {a₁ b₁ a₂ b₂ : ℝ≥0}, a₁ ≤ b₁ → a₂ ≤ b₂ → b₁ ≤ a₂ →
      ∫ ω, (innovation Z Xhat G b₁ ω - innovation Z Xhat G a₁ ω) *
        (innovation Z Xhat G b₂ ω - innovation Z Xhat G a₂ ω) ∂P = 0 := by
    intro a₁ b₁ a₂ b₂ hab₁ hab₂ hb₁a₂
    have hW : (h.memLp_innovation hXhat b₁).toLp (innovation Z Xhat G b₁) -
        (h.memLp_innovation hXhat a₁).toLp (innovation Z Xhat G a₁) ∈ linearClosedSpan Z P a₂ :=
      linearClosedSpan_mono_inno Z hb₁a₂ (Submodule.sub_mem _
        (h.innovation_mem_linearClosedSpan hXhat b₁)
        (linearClosedSpan_mono_inno Z hab₁ (h.innovation_mem_linearClosedSpan hXhat a₁)))
    rw [← h.integral_mul_innovation_sub_eq_zero hXhat hab₂ hW]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((h.memLp_innovation hXhat b₁).toLp (innovation Z Xhat G b₁))
      ((h.memLp_innovation hXhat a₁).toLp (innovation Z Xhat G a₁)),
      (h.memLp_innovation hXhat b₁).coeFn_toLp, (h.memLp_innovation hXhat a₁).coeFn_toLp]
      with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  rcases hdisj with hd | hd
  · exact key h₁ h₂ hd
  · rw [← key h₂ h₁ hd]
    congr 1
    funext ω
    ring

/-! ### The variance of the innovation

Let `ψ(u) = E[N_u²] - ∫_0^u D²`, so `ψ(0) = 0`. For `s ≤ u ≤ T`, the increments of `N` and of
`I_u = ∫_0^u D dV` are orthogonal to their pasts, so `ψ(u) - ψ(s) = E[(A + B)²] - E[B²]` with
`A = ∫_0^u 1_{(s, ∞)} G (X - X̂) dr` and `B = I_u - I_s`. Here `E[A²] ≤ M² R (u - s)²`, by
Fubini's theorem applied to `E[A · A]` and the Cauchy–Schwarz inequality, and
`E[B²] ≤ M² (u - s)` by the Itô isometry, so `|ψ(u) - ψ(s)| ≤ ε (u - s) + C_ε (u - s)²` for
every `ε > 0`. Summing over a uniform partition of `[0, T]` gives `ψ(T) = ψ(0) = 0`. The book
uses Itô's formula for `N_t²` instead. -/

section Helpers3

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The Cauchy–Schwarz inequality in `L²(P)`**: `|E[f g]| ≤ √E[f²] √E[g²]`. -/
private lemma abs_integral_mul_le_inno {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ ω, f ω * g ω ∂P| ≤ √(∫ ω, f ω ^ 2 ∂P) * √(∫ ω, g ω ^ 2 ∂P) := by
  have e1 : ∫ ω, f ω * g ω ∂P = inner ℝ (hf.toLp f) (hg.toLp g) := by
    rw [inner_eq_integral_mul_inno]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
    rw [h1, h2]
  have e2 : ∀ {u : Ω → ℝ} (hu : MemLp u 2 P), ‖hu.toLp u‖ = √(∫ ω, u ω ^ 2 ∂P) := by
    intro u hu
    rw [← Real.sqrt_sq (norm_nonneg (hu.toLp u)), ← integral_sq_eq_norm_sq_inno]
    congr 1
    exact integral_congr_ae (hu.coeFn_toLp.mono fun ω hω ↦ by simp only [hω])
  rw [e1, ← e2 hf, ← e2 hg]
  exact abs_real_inner_le_norm _ _

/-- **Pythagoras for an orthogonal increment**: if `E[f (g - f)] = 0`, then
`E[g²] = E[f²] + E[(g - f)²]`. -/
private lemma integral_sq_eq_add_of_orth_inno {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (horth : ∫ ω, f ω * (g ω - f ω) ∂P = 0) :
    ∫ ω, g ω ^ 2 ∂P = ∫ ω, f ω ^ 2 ∂P + ∫ ω, (g ω - f ω) ^ 2 ∂P := by
  have h1 : Integrable (fun ω ↦ f ω ^ 2) P := hf.integrable_sq
  have h2 : Integrable (fun ω ↦ 2 * (f ω * (g ω - f ω))) P :=
    (hf.integrable_mul (hg.sub hf)).const_mul 2
  have h3 : Integrable (fun ω ↦ (g ω - f ω) ^ 2) P := (hg.sub hf).integrable_sq
  have h12 : Integrable (fun ω ↦ f ω ^ 2 + 2 * (f ω * (g ω - f ω))) P := h1.add h2
  calc ∫ ω, g ω ^ 2 ∂P = ∫ ω, (f ω ^ 2 + 2 * (f ω * (g ω - f ω)) + (g ω - f ω) ^ 2) ∂P := by
        congr 1
        funext ω
        ring
    _ = ∫ ω, f ω ^ 2 ∂P + 2 * ∫ ω, f ω * (g ω - f ω) ∂P + ∫ ω, (g ω - f ω) ^ 2 ∂P := by
        rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul]
    _ = ∫ ω, f ω ^ 2 ∂P + ∫ ω, (g ω - f ω) ^ 2 ∂P := by
        rw [horth, mul_zero, add_zero]

/-- `|a² + 2ab| ≤ (1 + η⁻¹) a² + η b²` for `η > 0`. -/
private lemma abs_sq_add_two_mul_le_inno {a b η : ℝ} (hη : 0 < η) :
    |a ^ 2 + 2 * (a * b)| ≤ (1 + η⁻¹) * a ^ 2 + η * b ^ 2 := by
  have hη' : η ≠ 0 := hη.ne'
  have h1 : 0 ≤ η⁻¹ * (a - η * b) ^ 2 := by positivity
  have h2 : 0 ≤ η⁻¹ * (a + η * b) ^ 2 := by positivity
  have e1 : η⁻¹ * (a - η * b) ^ 2 = η⁻¹ * a ^ 2 - 2 * (a * b) + η * b ^ 2 := by
    field_simp
    ring
  have e2 : η⁻¹ * (a + η * b) ^ 2 = η⁻¹ * a ^ 2 + 2 * (a * b) + η * b ^ 2 := by
    field_simp
    ring
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg a]

/-- `|E[(A + B)²] - E[B²]| ≤ (1 + η⁻¹) E[A²] + η E[B²]` for `A, B ∈ L²(P)` and `η > 0`. -/
private lemma abs_integral_add_sq_sub_le_inno {A B : Ω → ℝ} (hA : MemLp A 2 P) (hB : MemLp B 2 P)
    {η : ℝ} (hη : 0 < η) :
    |∫ ω, (A ω + B ω) ^ 2 ∂P - ∫ ω, B ω ^ 2 ∂P| ≤
      (1 + η⁻¹) * ∫ ω, A ω ^ 2 ∂P + η * ∫ ω, B ω ^ 2 ∂P := by
  have h1 : Integrable (fun ω ↦ (A ω + B ω) ^ 2) P := (hA.add hB).integrable_sq
  have h2 : Integrable (fun ω ↦ B ω ^ 2) P := hB.integrable_sq
  have h3 : Integrable (fun ω ↦ A ω ^ 2) P := hA.integrable_sq
  have h4 : Integrable (fun ω ↦ (1 + η⁻¹) * A ω ^ 2 + η * B ω ^ 2) P :=
    (h3.const_mul _).add (h2.const_mul _)
  rw [← integral_sub h1 h2]
  calc |∫ ω, ((A ω + B ω) ^ 2 - B ω ^ 2) ∂P| ≤ ∫ ω, |(A ω + B ω) ^ 2 - B ω ^ 2| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, ((1 + η⁻¹) * A ω ^ 2 + η * B ω ^ 2) ∂P := by
        refine integral_mono (h1.sub h2).abs h4 fun ω ↦ ?_
        calc |(A ω + B ω) ^ 2 - B ω ^ 2| = |A ω ^ 2 + 2 * (A ω * B ω)| := by
              congr 1
              ring
          _ ≤ (1 + η⁻¹) * A ω ^ 2 + η * B ω ^ 2 := abs_sq_add_two_mul_le_inno hη
    _ = (1 + η⁻¹) * ∫ ω, A ω ^ 2 ∂P + η * ∫ ω, B ω ^ 2 ∂P := by
        rw [integral_add (h3.const_mul _) (h2.const_mul _), integral_const_mul,
          integral_const_mul]

/-- Lebesgue measure on `[0, t]` has total mass `t`. -/
private lemma timeVolume_real_univ_inno (t : ℝ≥0) : (timeVolume 0 t).real univ = t := by
  rw [measureReal_def, timeVolume_univ, NNReal.coe_zero, sub_zero,
    ENNReal.toReal_ofReal t.coe_nonneg]

/-- If `|f| ≤ M 1_{(s, ∞)}` almost everywhere on `[0, t]`, then `|∫_0^t f| ≤ M (t - s)`. -/
private lemma abs_integral_le_of_le_indicator_inno {f : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    {M : ℝ} (hf : ∀ᵐ r ∂(timeVolume 0 t), |f r| ≤ (Ioi s).indicator (fun _ ↦ M) r) :
    |∫ r, f r ∂(timeVolume 0 t)| ≤ M * ((t : ℝ) - s) := by
  have hg : Integrable ((Ioi s).indicator fun _ ↦ M) (timeVolume 0 t) :=
    (integrable_const M).indicator measurableSet_Ioi
  have h1 := norm_integral_le_of_norm_le hg (hf.mono fun r hr ↦ by rwa [Real.norm_eq_abs])
  rw [Real.norm_eq_abs] at h1
  refine h1.trans (le_of_eq ?_)
  rw [← integral_timeVolume_sub_integral_timeVolume hst (integrable_const M), integral_const,
    integral_const, timeVolume_real_univ_inno, timeVolume_real_univ_inno, smul_eq_mul, smul_eq_mul]
  ring

/-- **A function with increments `o(t - s)` is constant**: if for every `ε > 0` there is `C` with
`|f t - f s| ≤ ε (t - s) + C (t - s)²` for `s ≤ t ≤ T`, then `f T = f 0`. -/
private lemma eq_of_abs_sub_le_inno {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : ∀ ε > 0, ∃ C : ℝ, ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      |f t - f s| ≤ ε * ((t : ℝ) - s) + C * ((t : ℝ) - s) ^ 2) :
    f T = f 0 := by
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rw [zero_add]
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  obtain ⟨C, hC⟩ := hf (δ / (2 * (T + 1))) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * |C| * (T : ℝ) ^ 2 / δ)
  have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  set N : ℕ := n + 1 with hN
  let τ : ℕ → ℝ≥0 := fun k ↦ T * k / N
  have hτr : ∀ k, (τ k : ℝ) = T * k / N := fun k ↦ by simp [τ]
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτN : τ N = T := by
    rw [← NNReal.coe_inj, hτr]
    field_simp
  have hstep : ∀ k < N, |f (τ (k + 1)) - f (τ k)| ≤
      δ / (2 * (T + 1)) * (T / N) + |C| * (T / N) ^ 2 := by
    intro k hk
    have hle : τ k ≤ τ (k + 1) := by
      rw [← NNReal.coe_le_coe, hτr, hτr]
      gcongr
      linarith
    have hlt : τ (k + 1) ≤ T := by
      rw [← NNReal.coe_le_coe, hτr, div_le_iff₀ hNpos]
      have hk' : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
      nlinarith
    have hd : ((τ (k + 1) : ℝ) - τ k) = T / N := by
      rw [hτr, hτr]
      push_cast
      ring
    have := hC _ _ hle hlt
    rw [hd] at this
    refine this.trans ?_
    gcongr
    exact le_abs_self C
  calc |f T - f 0| = |∑ k ∈ Finset.range N, (f (τ (k + 1)) - f (τ k))| := by
        rw [Finset.sum_range_sub (fun k ↦ f (τ k)), hτN, hτ0]
    _ ≤ ∑ k ∈ Finset.range N, |f (τ (k + 1)) - f (τ k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, (δ / (2 * (T + 1)) * (T / N) + |C| * (T / N) ^ 2) :=
        Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.1 hk)
    _ = δ / (2 * (T + 1)) * T + |C| * T ^ 2 / N := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
    _ ≤ δ / 2 + δ / 2 := by
        gcongr ?_ + ?_
        · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        · rw [div_le_iff₀ hNpos]
          have h1 : 2 * |C| * (T : ℝ) ^ 2 < δ * N := by
            rw [div_lt_iff₀ hδ] at hn
            have : (n : ℝ) ≤ N := by
              rw [hN]
              push_cast
              linarith
            nlinarith
          nlinarith
    _ = δ := by ring

/-- **The drift over a short interval**: if `K` vanishes on `[0, s]` and is bounded by `M` on
`[0, t]`, and `E[e_r²] ≤ R` for almost every `r ≤ t`, then
`E[(∫_0^t K(r) e_r dr)²] ≤ M² R (t - s)²`. -/
private lemma integral_sq_integral_mul_le_inno [IsProbabilityMeasure P] {e : ℝ≥0 → Ω → ℝ}
    {s t : ℝ≥0} (hst : s ≤ t) (hem : Measurable (Function.uncurry e))
    (he : MemLp (Function.uncurry e) 2 ((timeVolume 0 t).prod P)) {K : ℝ≥0 → ℝ}
    (hKm : Measurable K) {M R : ℝ} (hM0 : 0 ≤ M) (hR0 : 0 ≤ R) (hKM : ∀ r ≤ t, |K r| ≤ M)
    (hK0 : ∀ r ≤ s, K r = 0)
    (heR : ∀ᵐ r ∂(timeVolume 0 t), MemLp (e r) 2 P ∧ ∫ ω, e r ω ^ 2 ∂P ≤ R) :
    ∫ ω, (∫ r, K r * e r ω ∂(timeVolume 0 t)) ^ 2 ∂P ≤ M ^ 2 * R * ((t : ℝ) - s) ^ 2 := by
  have hA := memLp_integral_mul_timeVolume hem he hKm hKM
  obtain ⟨-, hfub⟩ := integral_mul_integral_timeVolume hA he hKm hKM
  have hQ0 : 0 ≤ ∫ ω, (∫ r, K r * e r ω ∂(timeVolume 0 t)) ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have hQeq : ∫ ω, (∫ r, K r * e r ω ∂(timeVolume 0 t)) ^ 2 ∂P =
      ∫ r, K r * ∫ ω, (∫ r', K r' * e r' ω ∂(timeVolume 0 t)) * e r ω ∂P ∂(timeVolume 0 t) := by
    rw [← hfub]
    simp only [sq]
  have hbound : ∀ᵐ r ∂(timeVolume 0 t),
      |K r * ∫ ω, (∫ r', K r' * e r' ω ∂(timeVolume 0 t)) * e r ω ∂P| ≤
        (Ioi s).indicator
          (fun _ ↦ M * (√(∫ ω, (∫ r', K r' * e r' ω ∂(timeVolume 0 t)) ^ 2 ∂P) * √R)) r := by
    filter_upwards [heR, ae_mem_Icc_timeVolume_inno t] with r hr hrt
    by_cases hsr : r ∈ Ioi s
    · rw [Set.indicator_of_mem hsr, abs_mul]
      refine mul_le_mul (hKM r hrt.2) ((abs_integral_mul_le_inno hA hr.1).trans ?_)
        (abs_nonneg _) hM0
      gcongr
      exact hr.2
    · rw [Set.indicator_of_notMem hsr, hK0 r (not_lt.1 (Set.mem_Ioi.not.1 hsr)), zero_mul,
        abs_zero]
  have h1 := abs_integral_le_of_le_indicator_inno hst hbound
  rw [← hQeq, abs_of_nonneg hQ0] at h1
  set Q := ∫ ω, (∫ r, K r * e r ω ∂(timeVolume 0 t)) ^ 2 ∂P with hQ
  have hts : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
  have hc : 0 ≤ M * √R * ((t : ℝ) - s) := mul_nonneg (mul_nonneg hM0 (Real.sqrt_nonneg _)) hts
  have h2 : √Q ≤ M * √R * ((t : ℝ) - s) := by
    rcases (Real.sqrt_nonneg Q).eq_or_lt with h0 | hpos
    · rw [← h0]
      exact hc
    · refine le_of_mul_le_mul_right ?_ hpos
      rw [Real.mul_self_sqrt hQ0]
      calc Q ≤ M * (√Q * √R) * ((t : ℝ) - s) := h1
        _ = M * √R * ((t : ℝ) - s) * √Q := by ring
  calc Q = √Q ^ 2 := (Real.sq_sqrt hQ0).symm
    _ ≤ (M * √R * ((t : ℝ) - s)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    _ = M ^ 2 * R * ((t : ℝ) - s) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hR0]

end Helpers3

/-- **The Itô isometry for the noise**: in the linear filtering problem,
`E[(∫_0^u D dV)²] = ∫_0^u D²`. -/
private lemma IsLinearFilteringProblem.integral_noise_sq_inno {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    (u : ℝ≥0) :
    ∫ ω, itoIntegral V ℱ P 0 u (fun r _ ↦ D r) ω ^ 2 ∂P = ∫ r, D r ^ 2 ∂(timeVolume 0 u) := by
  obtain ⟨hm, ha, hD⟩ := h.memV_D_inno u
  rw [integral_sq_itoIntegral h.isFilteredPreBrownianReal_V hm ha hD]
  simp

/-- **The variance of the noise increments**: in the linear filtering problem, for `s ≤ u`,
`E[(∫_0^u D dV - ∫_0^s D dV)²] = ∫_0^u D² - ∫_0^s D²`. -/
private lemma IsLinearFilteringProblem.integral_noise_sub_sq_inno {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {s u : ℝ≥0} (hsu : s ≤ u) :
    ∫ ω, (itoIntegral V ℱ P 0 u (fun r _ ↦ D r) ω -
      itoIntegral V ℱ P 0 s (fun r _ ↦ D r) ω) ^ 2 ∂P =
        ∫ r, D r ^ 2 ∂(timeVolume 0 u) - ∫ r, D r ^ 2 ∂(timeVolume 0 s) := by
  obtain ⟨hm, ha, hDs⟩ := h.memV_D_inno s
  have hYm : AEStronglyMeasurable[ℱ s] (itoIntegral V ℱ P 0 s (fun r _ ↦ D r)) P :=
    aestronglyMeasurable_itoIntegral h.isFilteredPreBrownianReal_V hm ha hDs
  have horth := h.integral_mul_noise_sub_inno hsu hYm (Lp.memLp _)
  have := integral_sq_eq_add_of_orth_inno (Lp.memLp (itoIntegral V ℱ P 0 s (fun r _ ↦ D r)))
    (Lp.memLp (itoIntegral V ℱ P 0 u (fun r _ ↦ D r))) horth
  rw [h.integral_noise_sq_inno, h.integral_noise_sq_inno] at this
  linarith

/-- **Orthogonal increments in the variance**: in the linear filtering problem, for `s ≤ u`,
`E[N_u²] = E[N_s²] + E[(N_u - N_s)²]`. -/
private lemma IsLinearFilteringProblem.integral_innovation_sq_eq_add_inno {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) {s u : ℝ≥0} (hsu : s ≤ u) :
    ∫ ω, innovation Z Xhat G u ω ^ 2 ∂P = ∫ ω, innovation Z Xhat G s ω ^ 2 ∂P +
      ∫ ω, (innovation Z Xhat G u ω - innovation Z Xhat G s ω) ^ 2 ∂P := by
  refine integral_sq_eq_add_of_orth_inno (h.memLp_innovation hXhat s)
    (h.memLp_innovation hXhat u) ?_
  rw [← h.integral_mul_innovation_sub_eq_zero hXhat hsu
    (h.innovation_mem_linearClosedSpan hXhat s)]
  refine integral_congr_ae ?_
  filter_upwards [(h.memLp_innovation hXhat s).coeFn_toLp] with ω hω
  rw [hω]

/-- **The drift part of an increment of the innovation**: in the linear filtering problem, if
`|G| ≤ M` and `E[X_r²] ≤ R` on `[0, T]`, then for `s ≤ u ≤ T`,
`A = ∫_0^u 1_{(s, ∞)} G (X - X̂) dr` is in `L²(P)` with `E[A²] ≤ M² R (u - s)²`. -/
private lemma IsLinearFilteringProblem.drift_inno {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) {T : ℝ≥0} {M R : ℝ}
    (hM : ∀ r ≤ T, |G r| ≤ M) (hR : ∀ r ≤ T, ∫ ω, X r ω ^ 2 ∂P ≤ R) {s u : ℝ≥0} (hsu : s ≤ u)
    (huT : u ≤ T) :
    MemLp (fun ω ↦ ∫ r, (Ioi s).indicator G r * (X r ω - Xhat r ω) ∂(timeVolume 0 u)) 2 P ∧
      ∫ ω, (∫ r, (Ioi s).indicator G r * (X r ω - Xhat r ω) ∂(timeVolume 0 u)) ^ 2 ∂P ≤
        M ^ 2 * R * ((u : ℝ) - s) ^ 2 := by
  have hMu : ∀ r ≤ u, |G r| ≤ M := fun r hr ↦ hM r (hr.trans huT)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (zero_le))
  have hR0 : 0 ≤ R := (integral_nonneg fun ω ↦ sq_nonneg _).trans (hR 0 (zero_le))
  have hKm : Measurable ((Ioi s).indicator G) := h.measurable_G.indicator measurableSet_Ioi
  have hKM := abs_indicator_Ioi_le_inno (s := s) hMu
  have hem : Measurable (Function.uncurry fun r ω ↦ X r ω - Xhat r ω) :=
    h.system.measurable.sub hXhat.measurable
  have he : MemLp (Function.uncurry fun r ω ↦ X r ω - Xhat r ω) 2 ((timeVolume 0 u).prod P) :=
    (h.memLp_uncurry_state u).sub (h.memLp_uncurry_estimate hXhat u)
  refine ⟨memLp_integral_mul_timeVolume hem he hKm hKM, integral_sq_integral_mul_le_inno hsu hem
    he hKm hM0 hR0 hKM (fun r hr ↦ Set.indicator_of_notMem (not_lt.2 hr) _) ?_⟩
  filter_upwards [hXhat.ae_memLp_and_orthogonal u, ae_mem_Icc_timeVolume_inno u] with r hr hru
  obtain ⟨hXh, -, he2, -, -⟩ := hr
  exact ⟨(h.memLp_state r).sub hXh, he2.trans (hR r (hru.2.trans huT))⟩

/-- **The increments of `E[N_u²] - ∫_0^u D²`**: in the linear filtering problem, if `|G|, |D| ≤ M`
and `E[X_r²] ≤ R` on `[0, T]`, then for `η > 0` and `s ≤ u ≤ T` the increment of
`E[N_u²] - ∫_0^u D²` between `s` and `u` is at most `(1 + η⁻¹) M² R (u - s)² + η M² (u - s)`. -/
private lemma IsLinearFilteringProblem.abs_sub_le_inno {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) {T : ℝ≥0} {M R η : ℝ}
    (hM : ∀ r ≤ T, |G r| ≤ M ∧ |D r| ≤ M) (hR : ∀ r ≤ T, ∫ ω, X r ω ^ 2 ∂P ≤ R) (hη : 0 < η)
    {s u : ℝ≥0} (hsu : s ≤ u) (huT : u ≤ T) :
    |(∫ ω, innovation Z Xhat G u ω ^ 2 ∂P - ∫ r, D r ^ 2 ∂(timeVolume 0 u)) -
      (∫ ω, innovation Z Xhat G s ω ^ 2 ∂P - ∫ r, D r ^ 2 ∂(timeVolume 0 s))| ≤
        (1 + η⁻¹) * (M ^ 2 * R * ((u : ℝ) - s) ^ 2) + η * (M ^ 2 * ((u : ℝ) - s)) := by
  obtain ⟨hAL, hA2⟩ := h.drift_inno hXhat (fun r hr ↦ (hM r hr).1) hR hsu huT
  have hBL : MemLp (fun ω ↦ itoIntegral V ℱ P 0 u (fun r _ ↦ D r) ω -
      itoIntegral V ℱ P 0 s (fun r _ ↦ D r) ω) 2 P := (Lp.memLp _).sub (Lp.memLp _)
  have hB2 := h.integral_noise_sub_sq_inno hsu
  have hD2i : Integrable (fun r ↦ D r ^ 2) (timeVolume 0 u) :=
    (memLp_two_timeVolume_of_le_inno h.measurable_D fun r hr ↦
      (hM r (hr.trans huT)).2).integrable_sq
  have hB2le : ∫ ω, (itoIntegral V ℱ P 0 u (fun r _ ↦ D r) ω -
      itoIntegral V ℱ P 0 s (fun r _ ↦ D r) ω) ^ 2 ∂P ≤ M ^ 2 * ((u : ℝ) - s) := by
    rw [hB2, integral_timeVolume_sub_integral_timeVolume hsu hD2i]
    refine (le_abs_self _).trans (abs_integral_le_of_le_indicator_inno hsu ?_)
    filter_upwards [ae_mem_Icc_timeVolume_inno u] with r hr
    by_cases hsr : r ∈ Ioi s
    · simp only [Set.indicator_of_mem hsr, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM r (hr.2.trans huT)).2 2
    · simp only [Set.indicator_of_notMem hsr, abs_zero, le_refl]
  have hNAB : ∫ ω, (innovation Z Xhat G u ω - innovation Z Xhat G s ω) ^ 2 ∂P =
      ∫ ω, ((∫ r, (Ioi s).indicator G r * (X r ω - Xhat r ω) ∂(timeVolume 0 u)) +
        (itoIntegral V ℱ P 0 u (fun r _ ↦ D r) ω -
          itoIntegral V ℱ P 0 s (fun r _ ↦ D r) ω)) ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [h.innovation_sub_ae_eq_inno hXhat hsu] with ω hω
    rw [hω]
  have key := abs_integral_add_sq_sub_le_inno hAL hBL hη
  have hN := h.integral_innovation_sq_eq_add_inno hXhat hsu
  calc |(∫ ω, innovation Z Xhat G u ω ^ 2 ∂P - ∫ r, D r ^ 2 ∂(timeVolume 0 u)) -
        (∫ ω, innovation Z Xhat G s ω ^ 2 ∂P - ∫ r, D r ^ 2 ∂(timeVolume 0 s))|
      = |∫ ω, ((∫ r, (Ioi s).indicator G r * (X r ω - Xhat r ω) ∂(timeVolume 0 u)) +
          (itoIntegral V ℱ P 0 u (fun r _ ↦ D r) ω -
            itoIntegral V ℱ P 0 s (fun r _ ↦ D r) ω)) ^ 2 ∂P -
          ∫ ω, (itoIntegral V ℱ P 0 u (fun r _ ↦ D r) ω -
            itoIntegral V ℱ P 0 s (fun r _ ↦ D r) ω) ^ 2 ∂P| := by
        rw [hN, hNAB, hB2]
        congr 1
        ring
    _ ≤ _ := key
    _ ≤ (1 + η⁻¹) * (M ^ 2 * R * ((u : ℝ) - s) ^ 2) + η * (M ^ 2 * ((u : ℝ) - s)) := by
        gcongr

/-- **The variance of the innovation process** (Øksendal, Lemma 6.2.5 (ii)): in the
one-dimensional linear filtering problem, `E[N_t²] = ∫_0^t D²(s) ds`. -/
theorem IsLinearFilteringProblem.integral_innovation_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) (t : ℝ≥0) :
    ∫ ω, innovation Z Xhat G t ω ^ 2 ∂P = ∫ s, D s ^ 2 ∂(timeVolume 0 t) := by
  obtain ⟨M, hM⟩ := h.bounded t
  have hbdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ s ≤ T, |F s| ≤ M ∧ |C s| ≤ M := fun T ↦
    (h.bounded T).imp fun _ hM s hs ↦ ⟨(hM s hs).1, (hM s hs).2.1⟩
  obtain ⟨R, hR⟩ := h.system.memLp_two_of_linear h.isFilteredPreBrownianReal_U h.measurable_F
    h.measurable_C hbdd h.hasGaussianLaw_initial.memLp_two t
  have hψ := eq_of_abs_sub_le_inno (T := t) (f := fun u ↦
    ∫ ω, innovation Z Xhat G u ω ^ 2 ∂P - ∫ r, D r ^ 2 ∂(timeVolume 0 u)) ?_
  · have h0 : timeVolume 0 0 = 0 :=
      Measure.measure_univ_eq_zero.1 (by rw [timeVolume_univ]; simp)
    have hN0 : ∫ ω, innovation Z Xhat G 0 ω ^ 2 ∂P = 0 := by
      simp [innovation, h0, h.observation_zero]
    rw [hN0, h0, integral_zero_measure] at hψ
    linarith
  · intro ε hε
    have hη : 0 < ε / (M ^ 2 + 1) := by positivity
    refine ⟨(1 + (ε / (M ^ 2 + 1))⁻¹) * (M ^ 2 * R), fun s u hsu hut ↦ ?_⟩
    refine (h.abs_sub_le_inno hXhat (fun r hr ↦ ⟨(hM r hr).2.2.1, (hM r hr).2.2.2⟩)
      (fun r hr ↦ (hR r hr).2) hη hsu hut).trans ?_
    have hus : (0 : ℝ) ≤ (u : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hsu)
    have h1 : ε / (M ^ 2 + 1) * M ^ 2 ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg M]
    have h2 : ε / (M ^ 2 + 1) * (M ^ 2 * ((u : ℝ) - s)) ≤ ε * ((u : ℝ) - s) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 hus
    have e : (1 + (ε / (M ^ 2 + 1))⁻¹) * (M ^ 2 * R * ((u : ℝ) - s) ^ 2) =
        (1 + (ε / (M ^ 2 + 1))⁻¹) * (M ^ 2 * R) * ((u : ℝ) - s) ^ 2 := by ring
    linarith

/-- **The innovations span no more than the observations** (the inclusion of Øksendal,
Lemma 6.2.5 (iii) that the book calls clear): in the one-dimensional linear filtering problem,
`L(N, t) ⊆ L(Z, t)`. -/
theorem IsLinearFilteringProblem.linearClosedSpan_innovation_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) (t : ℝ≥0) :
    linearClosedSpan (innovation Z Xhat G) P t ≤ linearClosedSpan Z P t := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
    (Submodule.isClosed_topologicalClosure _)
  rintro W (hW | ⟨r, hr, hW⟩)
  · exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl hW))
  · have hWeq : W = (h.memLp_innovation hXhat r).toLp (innovation Z Xhat G r) :=
      Lp.ext (hW.trans (h.memLp_innovation hXhat r).coeFn_toLp.symm)
    rw [hWeq]
    exact linearClosedSpan_mono_inno Z hr (h.innovation_mem_linearClosedSpan hXhat r)

/-! ### The Gaussian law

Every `N_t` lies in `L(Z, t)`, which lies in the closed span `𝓗` of `1`, `X_0`, `U_s` and `V_s`
(`IsLinearFilteringProblem.integral_mul_observation_eq_zero`), whose elements are Gaussian. A
linear functional of `(N_{t₁}, …, N_{t_k})` is then an element of `𝓗`, and the Cramér–Wold device
concludes, as in the private `isGaussianProcess_of_forall_mem` of
`AnalysisBase.Stochastic.LinearFilteringGaussian`. -/

/-- **The observations lie in the Gaussian space**: in the linear filtering problem, `L(Z, t)` lies
in the closure in `L²(P)` of the span of `1`, `X_0`, `U_s` and `V_s`. -/
theorem IsLinearFilteringProblem.linearClosedSpan_le_closure_span_generators {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    (t : ℝ≥0) :
    linearClosedSpan Z P t ≤
      (Submodule.span ℝ (linearFilteringGenerators (X 0) U V P)).topologicalClosure := by
  have hU := h.isFilteredPreBrownianReal_U
  have hV := h.isFilteredPreBrownianReal_V
  have hX0 : MemLp (X 0) 2 P := h.hasGaussianLaw_initial.memLp_two
  have hUs : ∀ s, MemLp (U s) 2 P := fun s ↦ (hU.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hVs : ∀ s, MemLp (V s) 2 P := fun s ↦ (hV.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
    (Submodule.isClosed_topologicalClosure _)
  rintro W (hW | ⟨r, -, hW⟩)
  · exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl hW))
  · refine mem_topologicalClosure_span_iff.2 fun ξ hξ ↦ ?_
    have hgen : ∀ {Y : Ω → ℝ} (hY : MemLp Y 2 P),
        hY.toLp Y ∈ linearFilteringGenerators (X 0) U V P → ∫ ω, ξ ω * Y ω ∂P = 0 := by
      intro Y hY hmem
      rw [← hξ _ hmem]
      exact integral_congr_ae (hY.coeFn_toLp.mono fun ω hω ↦ by simp only [hω])
    have h0 := hgen hX0 (Or.inr (Or.inl hX0.coeFn_toLp))
    have hu : ∀ s, ∫ ω, ξ ω * U s ω ∂P = 0 := fun s ↦
      hgen (hUs s) (Or.inr (Or.inr (Or.inl ⟨s, (hUs s).coeFn_toLp⟩)))
    have hv : ∀ s, ∫ ω, ξ ω * V s ω ∂P = 0 := fun s ↦
      hgen (hVs s) (Or.inr (Or.inr (Or.inr ⟨s, (hVs s).coeFn_toLp⟩)))
    rw [← h.integral_mul_observation_eq_zero (Lp.memLp ξ) h0 hu hv r]
    exact integral_congr_ae (hW.mono fun ω hω ↦ by simp only [hω])

/-- **The innovation process is Gaussian** (Øksendal, Lemma 6.2.5 (iv)): in the one-dimensional
linear filtering problem, `N` is a Gaussian process. -/
theorem IsLinearFilteringProblem.isGaussianProcess_innovation {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    {Xhat : ℝ≥0 → Ω → ℝ} (hXhat : IsFilteringEstimate X Z Xhat P) :
    IsGaussianProcess (innovation Z Xhat G) P := by
  refine ⟨fun I ↦ ?_⟩
  have hNm : ∀ t, Measurable (innovation Z Xhat G t) := fun t ↦ by
    have hfm : Measurable fun z : ℝ≥0 × Ω ↦ G z.1 * Xhat z.1 z.2 :=
      (h.measurable_G.comp measurable_fst).mul hXhat.measurable
    have h1 : Measurable (Z t) := h.observation.measurable.comp measurable_prodMk_left
    have h2 : Measurable fun ω ↦ ∫ s, G s * Xhat s ω ∂(timeVolume 0 t) :=
      (StronglyMeasurable.integral_prod_left (μ := timeVolume 0 t)
        (f := fun s ω ↦ G s * Xhat s ω) hfm.stronglyMeasurable).measurable
    exact h1.sub h2
  have hm : Measurable fun ω ↦ I.restrict fun t ↦ innovation Z Xhat G t ω :=
    measurable_pi_iff.mpr fun i ↦ hNm i
  refine hasGaussianLaw_of_forall_continuousLinearMap hm.aemeasurable fun L ↦ ?_
  -- the coefficients of `L`
  set a : I → ℝ := fun i ↦ L (Pi.single i (1 : ℝ)) with ha
  have hL : ∀ v : I → ℝ, L v = ∑ i, a i * v i := by
    intro v
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hv : (Pi.single i (v i) : I → ℝ) = v i • (Pi.single i (1 : ℝ) : I → ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hv, map_smul, smul_eq_mul, ha, mul_comm]
  -- the corresponding element of `L(Z, ·)` and of the Gaussian space
  set Y : Lp ℝ 2 P := ∑ i : I, a i • (h.memLp_innovation hXhat i).toLp (innovation Z Xhat G i)
    with hYdef
  have hY : Y ∈ (Submodule.span ℝ (linearFilteringGenerators (X 0) U V P)).topologicalClosure :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (h.linearClosedSpan_le_closure_span_generators i (h.innovation_mem_linearClosedSpan hXhat i))
  have hcoe : ∀ᵐ ω ∂P, ∀ i : I, ((a i • (h.memLp_innovation hXhat i).toLp
      (innovation Z Xhat G i) : Lp ℝ 2 P) : Ω → ℝ) ω = a i * innovation Z Xhat G i ω := by
    rw [ae_all_iff]
    intro i
    filter_upwards [Lp.coeFn_smul (a i) ((h.memLp_innovation hXhat i).toLp
      (innovation Z Xhat G i)), (h.memLp_innovation hXhat i).coeFn_toLp] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  refine (h.hasGaussianLaw_of_mem_closure_span hY).congr ?_
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i : I ↦ a i • (h.memLp_innovation hXhat i).toLp (innovation Z Xhat G i)), hcoe]
    with ω h1 h2
  rw [hYdef, h1, Finset.sum_apply, hL]
  exact Finset.sum_congr rfl fun i _ ↦ h2 i

end AnalysisBase.Stochastic
