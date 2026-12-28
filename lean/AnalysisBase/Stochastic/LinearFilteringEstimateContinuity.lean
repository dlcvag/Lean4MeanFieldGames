/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.GaussianContinuousVersion
import AnalysisBase.Stochastic.LinearFilteringInnovationBrownian

/-! # A version of the estimate with continuous paths

Groundwork for Øksendal, *Stochastic Differential Equations*, Theorem 6.2.8. In the
one-dimensional linear filtering problem, let the estimate `X̂_t = P_{L(Z, t)}(X_t)` satisfy, for
every `t`, `X̂_t = c + ∫_0^t F X̂ ds + ∫_0^t K dN` with a constant `c` and a deterministic `K`,
where `N` is the innovation process. Then `E[(X̂_t - X̂_s)²] ≤ A (t - s)` for `s ≤ t ≤ T`: the
Cauchy–Schwarz inequality bounds the increments of the time integral, and the isometry for
integrals against `N`, whose increments are orthogonal to the past, bounds those of `∫ K dN`. The
increments of `X̂` are Gaussian, so by Kolmogorov's continuity theorem `X̂` has a version with every
path continuous.

## Main results

In the namespace `AnalysisBase.Stochastic.IsLinearFilteringProblem`:

* `exists_integral_sub_sq_le_of_ae_eq`: the bound on the increments.
* `exists_continuous_version_of_ae_eq`: the version with continuous paths. -/

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

section Helpers

/-- Almost every time of `timeVolume 0 t` is in `[0, t]` (as in `LinearFilteringGaussian`). -/
private lemma ae_mem_Icc_timeVolume_cont (t : ℝ≥0) : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Icc 0 t :=
  ae_restrict_mem measurableSet_Icc

/-- Lebesgue measure on `[0, t]` gives `(s, ∞)` the mass `t - s`, for `s ≤ t`. -/
private lemma timeVolume_real_Ioi_cont {s t : ℝ≥0} (hst : s ≤ t) :
    (timeVolume 0 t).real (Ioi s) = (t : ℝ) - s := by
  have hreal : ∀ u : ℝ≥0, (timeVolume 0 u).real univ = u := fun u ↦ by
    rw [measureReal_def, timeVolume_univ, NNReal.coe_zero, sub_zero,
      ENNReal.toReal_ofReal u.coe_nonneg]
  have h := integral_timeVolume_sub_integral_timeVolume hst
    (integrable_const (μ := timeVolume 0 t) (1 : ℝ))
  rw [integral_const, integral_const, hreal, hreal, integral_indicator_const _ measurableSet_Ioi,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one, mul_one] at h
  exact h.symm

/-- `E[(∫_0^t Y dr - ∫_0^s Y dr)²] ≤ (∫_0^T E[Y_r²] dr) (t - s)` for `Y ∈ L²([0, T] × Ω)`. -/
private lemma integral_sq_timeIntegral_sub_le_cont {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] {Y : ℝ≥0 → Ω → ℝ} {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    (hYm : Measurable (Function.uncurry Y))
    (hY : MemLp (Function.uncurry Y) 2 ((timeVolume 0 T).prod P)) :
    ∫ ω, (∫ r, Y r ω ∂(timeVolume 0 t) - ∫ r, Y r ω ∂(timeVolume 0 s)) ^ 2 ∂P ≤
      (∫ z, Function.uncurry Y z ^ 2 ∂((timeVolume 0 T).prod P)) * ((t : ℝ) - s) := by
  have hi : Integrable (fun z ↦ Function.uncurry Y z ^ 2) ((timeVolume 0 T).prod P) :=
    hY.integrable_sq
  have hts : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
  -- the Cauchy–Schwarz inequality on `(s, t]`, for almost every path
  have hpath : ∀ᵐ ω ∂P, (∫ r, Y r ω ∂(timeVolume 0 t) - ∫ r, Y r ω ∂(timeVolume 0 s)) ^ 2 ≤
      (∫ r, Y r ω ^ 2 ∂(timeVolume 0 T)) * ((t : ℝ) - s) := by
    filter_upwards [hi.prod_left_ae] with ω hω
    have hm : Measurable fun r ↦ Y r ω := hYm.comp (measurable_id.prodMk measurable_const)
    have hωt : Integrable (fun r ↦ Y r ω ^ 2) (timeVolume 0 t) :=
      hω.mono_measure (timeVolume_zero_mono htT)
    have h1 : Integrable (fun r ↦ Y r ω) (timeVolume 0 t) :=
      ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hωt).integrable one_le_two
    rw [integral_timeVolume_sub_integral_timeVolume hst h1, integral_indicator measurableSet_Ioi]
    calc (∫ r in Ioi s, Y r ω ∂(timeVolume 0 t)) ^ 2
        ≤ ((timeVolume 0 t).restrict (Ioi s)).real univ *
            ∫ r in Ioi s, Y r ω ^ 2 ∂(timeVolume 0 t) :=
          AnalysisBase.Lp.sq_integral_le_measureReal_univ_mul hm.aestronglyMeasurable
            hωt.restrict
      _ ≤ (∫ r, Y r ω ^ 2 ∂(timeVolume 0 T)) * ((t : ℝ) - s) := by
          rw [measureReal_restrict_apply_univ, timeVolume_real_Ioi_cont hst, mul_comm]
          exact mul_le_mul_of_nonneg_right (integral_mono_measure
            (Measure.restrict_le_self.trans (timeVolume_zero_mono htT))
            (ae_of_all _ fun r ↦ sq_nonneg _) hω) hts
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
    (hi.integral_prod_right.mul_const _) hpath).trans (le_of_eq ?_)
  rw [integral_mul_const, integral_prod_symm _ hi]

end Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {Xhat : ℝ≥0 → Ω → ℝ}

/-- `E[(∫_0^t K dN - ∫_0^s K dN)²] ≤ (M M')² (t - s)` if `|K| ≤ M` and `|D| ≤ M'` on `[0, t]`. -/
private lemma IsLinearFilteringProblem.integral_sq_innovationIntegral_sub_le_cont
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    {s t : ℝ≥0} (hst : s ≤ t) {K : ℝ≥0 → ℝ} (hKm : Measurable K) {M M' : ℝ}
    (hKM : ∀ r ≤ t, |K r| ≤ M) (hDM : ∀ r ≤ t, |D r| ≤ M') :
    MemLp (fun ω ↦ innovationIntegral X Xhat V G D ℱ P t K ω -
        innovationIntegral X Xhat V G D ℱ P s K ω) 2 P ∧
      ∫ ω, (innovationIntegral X Xhat V G D ℱ P t K ω -
        innovationIntegral X Xhat V G D ℱ P s K ω) ^ 2 ∂P ≤ (M * M') ^ 2 * ((t : ℝ) - s) := by
  have hKL : ∀ u ≤ t, MemLp K 2 (timeVolume 0 u) := fun u hu ↦
    MemLp.of_bound hKm.aestronglyMeasurable M (by
      filter_upwards [ae_mem_Icc_timeVolume_cont u] with r hr
      rw [Real.norm_eq_abs]
      exact hKM r (hr.2.trans hu))
  set Jt := innovationIntegral X Xhat V G D ℱ P t K with hJtdef
  set Js := innovationIntegral X Xhat V G D ℱ P s K with hJsdef
  have hJt : MemLp Jt 2 P := h.memLp_innovationIntegral hXhat hKm (hKL t le_rfl)
  have hJs : MemLp Js 2 P := h.memLp_innovationIntegral hXhat hKm (hKL s hst)
  refine ⟨hJt.sub hJs, ?_⟩
  -- the increment is orthogonal to `L(Z, s)`, which contains `∫_0^s K dN`
  have horth : ∫ ω, Js ω * (Jt ω - Js ω) ∂P = 0 := by
    rw [← h.integral_mul_innovationIntegral_sub_eq_zero hXhat hst hKm (hKL t le_rfl)
      (h.innovationIntegral_mem_linearClosedSpan hXhat hKm (hKL s hst))]
    refine integral_congr_ae ?_
    filter_upwards [hJs.coeFn_toLp] with ω hω
    rw [hω]
  -- so its second moment is a difference of second moments
  have hsplit : ∫ ω, (Jt ω - Js ω) ^ 2 ∂P = ∫ ω, Jt ω * Jt ω ∂P - ∫ ω, Js ω * Js ω ∂P := by
    have i1 : Integrable (fun ω ↦ Jt ω * Jt ω) P := hJt.integrable_mul hJt
    have i2 : Integrable (fun ω ↦ Js ω * Js ω) P := hJs.integrable_mul hJs
    have i3 : Integrable (fun ω ↦ 2 * (Js ω * (Jt ω - Js ω))) P :=
      (hJs.integrable_mul (hJt.sub hJs)).const_mul 2
    have i12 : Integrable (fun ω ↦ Jt ω * Jt ω - Js ω * Js ω) P := i1.sub i2
    calc ∫ ω, (Jt ω - Js ω) ^ 2 ∂P
        = ∫ ω, (Jt ω * Jt ω - Js ω * Js ω - 2 * (Js ω * (Jt ω - Js ω))) ∂P := by
          congr 1
          funext ω
          ring
      _ = ∫ ω, Jt ω * Jt ω ∂P - ∫ ω, Js ω * Js ω ∂P := by
          rw [integral_sub i12 i3, integral_sub i1 i2, integral_const_mul, horth, mul_zero,
            sub_zero]
  -- by the isometry the difference is `∫_0^t K² D² dr - ∫_0^s K² D² dr`, and `K² D² ≤ (M M')²`
  have hbound : ∀ᵐ r ∂(timeVolume 0 t), ‖K r * K r * D r ^ 2‖ ≤ (M * M') ^ 2 := by
    filter_upwards [ae_mem_Icc_timeVolume_cont t] with r hr
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hKM r hr.2)
    have e : K r * K r * D r ^ 2 = (K r * D r) ^ 2 := by ring
    rw [e, norm_pow, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_le_mul (hKM r hr.2) (hDM r hr.2) (abs_nonneg _) hM0) 2
  have hint : Integrable (fun r ↦ K r * K r * D r ^ 2) (timeVolume 0 t) :=
    Integrable.of_bound ((hKm.mul hKm).mul (h.measurable_D.pow_const 2)).aestronglyMeasurable
      ((M * M') ^ 2) hbound
  rw [hsplit, hJtdef, hJsdef,
    h.integral_innovationIntegral_mul_innovationIntegral hXhat hKm hKm hKM hKM,
    h.integral_innovationIntegral_mul_innovationIntegral hXhat hKm hKm
      (fun r hr ↦ hKM r (hr.trans hst)) (fun r hr ↦ hKM r (hr.trans hst)),
    integral_timeVolume_sub_integral_timeVolume hst hint, integral_indicator measurableSet_Ioi,
    ← timeVolume_real_Ioi_cont hst, ← measureReal_restrict_apply_univ]
  exact (le_abs_self _).trans (norm_integral_le_of_norm_le_const (ae_restrict_of_ae hbound))

/-- **The increments of the estimate in `L²(P)`**: in the linear filtering problem, if
`X̂_t = c + ∫_0^t F X̂ ds + ∫_0^t K dN` almost surely for every `t ≤ T`, with `K` measurable and
bounded on `[0, T]`, then there is a constant `A` with `E[(X̂_t - X̂_s)²] ≤ A (t - s)` for
`s ≤ t ≤ T`. -/
theorem IsLinearFilteringProblem.exists_integral_sub_sq_le_of_ae_eq
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    {T : ℝ≥0} {K : ℝ≥0 → ℝ} (hKm : Measurable K) {M : ℝ} (hKM : ∀ s ≤ T, |K s| ≤ M) {c : ℝ}
    (hfilter : ∀ t ≤ T, Xhat t =ᵐ[P] fun ω ↦ c + ∫ s, F s * Xhat s ω ∂(timeVolume 0 t) +
      innovationIntegral X Xhat V G D ℱ P t K ω) :
    ∃ A : ℝ, ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      ∫ ω, (Xhat t ω - Xhat s ω) ^ 2 ∂P ≤ A * ((t : ℝ) - s) := by
  obtain ⟨M', hM'⟩ := h.bounded T
  -- the drift `F X̂` is square integrable on `[0, T] × Ω`
  have hFm : Measurable (Function.uncurry fun r ω ↦ F r * Xhat r ω) :=
    (h.measurable_F.comp measurable_fst).mul hXhat.measurable
  have hFL : MemLp (Function.uncurry fun r ω ↦ F r * Xhat r ω) 2 ((timeVolume 0 T).prod P) := by
    refine (h.memLp_uncurry_estimate hXhat T).of_le_mul (c := M') hFm.aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := timeVolume 0 T) (ν := P)).ae
      (ae_mem_Icc_timeVolume_cont T)] with z hz
    simp only [Function.uncurry, norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using (hM' z.1 hz.2).1) (norm_nonneg _)
  refine ⟨2 * ∫ z, Function.uncurry (fun r ω ↦ F r * Xhat r ω) z ^ 2 ∂((timeVolume 0 T).prod P) +
    2 * (M * M') ^ 2, fun s t hst htT ↦ ?_⟩
  -- the increment of the drift, and that of the integral against the innovation
  have hA := integral_sq_timeIntegral_sub_le_cont hst htT hFm hFL
  obtain ⟨hJL, hJ⟩ := h.integral_sq_innovationIntegral_sub_le_cont hXhat hst hKm
    (fun r hr ↦ hKM r (hr.trans htT)) (fun r hr ↦ (hM' r (hr.trans htT)).2.2.2)
  have hAL : MemLp (fun ω ↦ ∫ r, F r * Xhat r ω ∂(timeVolume 0 t) -
      ∫ r, F r * Xhat r ω ∂(timeVolume 0 s)) 2 P :=
    (memLp_integral_mul_timeVolume hXhat.measurable (h.memLp_uncurry_estimate hXhat t)
      h.measurable_F fun r hr ↦ (hM' r (hr.trans htT)).1).sub
    (memLp_integral_mul_timeVolume hXhat.measurable (h.memLp_uncurry_estimate hXhat s)
      h.measurable_F fun r hr ↦ (hM' r (hr.trans (hst.trans htT))).1)
  have i1 : Integrable (fun ω ↦ 2 * (∫ r, F r * Xhat r ω ∂(timeVolume 0 t) -
      ∫ r, F r * Xhat r ω ∂(timeVolume 0 s)) ^ 2) P := hAL.integrable_sq.const_mul 2
  have i2 : Integrable (fun ω ↦ 2 * (innovationIntegral X Xhat V G D ℱ P t K ω -
      innovationIntegral X Xhat V G D ℱ P s K ω) ^ 2) P := hJL.integrable_sq.const_mul 2
  -- `(a + b)² ≤ 2 a² + 2 b²`
  have hle : ∫ ω, (Xhat t ω - Xhat s ω) ^ 2 ∂P ≤
      ∫ ω, (2 * (∫ r, F r * Xhat r ω ∂(timeVolume 0 t) -
          ∫ r, F r * Xhat r ω ∂(timeVolume 0 s)) ^ 2 +
        2 * (innovationIntegral X Xhat V G D ℱ P t K ω -
          innovationIntegral X Xhat V G D ℱ P s K ω) ^ 2) ∂P := by
    refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _) (i1.add i2) ?_
    filter_upwards [hfilter t htT, hfilter s (hst.trans htT)] with ω h1 h2
    rw [h1, h2]
    nlinarith [sq_nonneg ((∫ r, F r * Xhat r ω ∂(timeVolume 0 t) -
      ∫ r, F r * Xhat r ω ∂(timeVolume 0 s)) - (innovationIntegral X Xhat V G D ℱ P t K ω -
        innovationIntegral X Xhat V G D ℱ P s K ω))]
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul] at hle
  linarith

/-- **A version of the estimate with continuous paths**: in the linear filtering problem, let
`X̂_t` represent `P_{L(Z, t)}(X_t)` for every `t`, and let
`X̂_t = c + ∫_0^t F X̂ ds + ∫_0^t K dN` almost surely for every `t`, with `K` measurable and bounded
on bounded intervals. Then `X̂` has a jointly measurable version with every path continuous. -/
theorem IsLinearFilteringProblem.exists_continuous_version_of_ae_eq
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    (hproj : ∀ t, ∃ W ∈ linearClosedSpan Z P t, (W : Ω → ℝ) =ᵐ[P] Xhat t)
    {K : ℝ≥0 → ℝ} (hKm : Measurable K) (hK : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ s ≤ T, |K s| ≤ M) {c : ℝ}
    (hfilter : ∀ t, Xhat t =ᵐ[P] fun ω ↦ c + ∫ s, F s * Xhat s ω ∂(timeVolume 0 t) +
      innovationIntegral X Xhat V G D ℱ P t K ω) :
    ∃ Y : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry Y) ∧ (∀ ω, Continuous fun t ↦ Y t ω) ∧
      ∀ t, Y t =ᵐ[P] Xhat t := by
  refine exists_continuous_version_of_hasGaussianLaw_sub (fun t ↦ ?_) (fun s t _ ↦ ?_) fun T ↦ ?_
  · have hm : Measurable (Xhat t) := hXhat.measurable.comp measurable_prodMk_left
    exact hm.aemeasurable
  · -- `X̂_t - X̂_s` represents an element of the Gaussian space
    obtain ⟨Wt, hWt, hWtX⟩ := hproj t
    obtain ⟨Ws, hWs, hWsX⟩ := hproj s
    refine (h.hasGaussianLaw_of_mem_closure_span (Submodule.sub_mem _
      (h.linearClosedSpan_le_closure_span_generators t hWt)
      (h.linearClosedSpan_le_closure_span_generators s hWs))).congr ?_
    filter_upwards [Lp.coeFn_sub Wt Ws, hWtX, hWsX] with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  · obtain ⟨M, hM⟩ := hK T
    exact h.exists_integral_sub_sq_le_of_ae_eq hXhat hKm hM fun t _ ↦ hfilter t

end AnalysisBase.Stochastic
