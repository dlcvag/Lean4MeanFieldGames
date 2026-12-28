/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ContinuousItoProcess
import AnalysisBase.Stochastic.ItoDensity
import AnalysisBase.Stochastic.ItoIntegralSplit
import AnalysisBase.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.ItoIntegrationByPartsDeterministic
import AnalysisBase.Stochastic.ItoProcess
import AnalysisBase.Stochastic.SDEEstimate
import AnalysisBase.TimeSpaces.CauchyLipschitz

/-! # Second moments of a linear equation with additive noise

Øksendal, *Stochastic Differential Equations*, Section 6.2, studies the linear system (6.2.3)
`dX_t = F(t) X_t dt + C(t) dU_t`, with `F` and `C` bounded on bounded intervals, and his proof of
Lemma 6.2.3 uses that `X_t` is square integrable. This file proves it: for a continuous Itô process
`X` with drift `F(t) X_t` and diffusion `C(t)`, where `F, C` are measurable and bounded on bounded
intervals and `X_0 ∈ L²`, the second moments `E[X_t²]` are bounded on every interval `[0, T]`, and
`X` is square integrable on `[0, T] × Ω`.

The proof uses no stochastic calculus beyond the Itô isometry. Write
`X_t = X_0 + ∫_0^t F X ds + K_t`, where `K_t = X_t - X_0 - ∫_0^t F X ds` is, almost surely for each
`t`, the Itô integral
`∫_0^t C dB`, so that `E[K_t²] = ∫_0^t C² ds ≤ M² T` by the Itô isometry. Along a continuous path,
`|X_t| ≤ a_t + M ∫_0^t |X_s| ds` with `a_t = |X_0| + |K_t|`, and Grönwall's inequality with the
forcing `a` (`le_add_mul_exp_mul_integral_of_le`) gives `|X_t| ≤ a_t + M e^{M t} ∫_0^t a_s ds`.
Squaring, the Cauchy–Schwarz inequality and Tonelli's theorem bound `E[X_t²]` by the second moments
of `X_0` and of the `K_s`. The time integral in `K` is taken over `[0, T]` against an indicator, so
that `K` is jointly measurable in `(s, ω)`.

## Main results

* `AnalysisBase.Stochastic.IsContinuousItoProcess.memLp_two_of_linear`: `X_t ∈ L²(P)`, with
  `E[X_t²]` bounded on `[0, T]`.
* `AnalysisBase.Stochastic.IsContinuousItoProcess.memLp_uncurry_of_linear`: `X` is square
  integrable on `[0, T] × Ω`. -/

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### Grönwall's inequality with a forcing term -/

/-- **Grönwall's inequality with a nonnegative forcing term**: if `ψ` and `a` are integrable on
`[0, T]`, `a ≥ 0` there, and `ψ t ≤ a t + M ∫_0^t ψ` for `t ∈ [0, T]`, with `M ≥ 0`, then
`ψ t ≤ a t + M e^{M t} ∫_0^t a`. Neither `ψ` nor `a` need be continuous: Grönwall's inequality is
applied to the primitive of `ψ`. -/
private lemma le_add_mul_exp_mul_integral_of_le {ψ a : ℝ → ℝ} {M T : ℝ} (hM : 0 ≤ M)
    (hψ : IntervalIntegrable ψ volume 0 T) (ha : IntervalIntegrable a volume 0 T)
    (ha0 : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    (h : ∀ t ∈ Icc 0 T, ψ t ≤ a t + M * ∫ s in (0 : ℝ)..t, ψ s) :
    ∀ t ∈ Icc 0 T, ψ t ≤ a t + M * Real.exp (M * t) * ∫ s in (0 : ℝ)..t, a s := by
  intro t₀ ht₀
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  have hsub : ∀ t ∈ Icc 0 T, uIcc 0 t ⊆ uIcc 0 T := fun t ht ↦ by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right ht.2
  set I : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ψ s with hI
  have hIc : ContinuousOn I (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hψ left_mem_uIcc
    rwa [uIcc_of_le hT] at h
  have hIi : ∀ t ∈ Icc 0 T, IntervalIntegrable I volume 0 t := fun t ht ↦
    (hIc.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hai : ∀ t ∈ Icc 0 T, IntervalIntegrable a volume 0 t := fun t ht ↦ ha.mono_set (hsub t ht)
  have hψi : ∀ t ∈ Icc 0 T, IntervalIntegrable ψ volume 0 t := fun t ht ↦ hψ.mono_set (hsub t ht)
  set A := ∫ s in (0 : ℝ)..t₀, a s with hA
  have hbound : ∀ t ∈ Icc 0 t₀, I t ≤ A + M * ∫ s in (0 : ℝ)..t, I s := by
    intro t ht
    have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans ht₀.2⟩
    have hAt : ∫ s in (0 : ℝ)..t, a s ≤ A := by
      refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_ (hai t₀ ht₀)
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_)
      exact ha0 s ⟨hs.1.le, hs.2.trans ht₀.2⟩
    calc I t = ∫ s in (0 : ℝ)..t, ψ s := rfl
      _ ≤ ∫ s in (0 : ℝ)..t, (a s + M * I s) := by
          refine intervalIntegral.integral_mono_on ht.1 (hψi t htT)
            ((hai t htT).add ((hIi t htT).const_mul M)) fun s hs ↦ ?_
          exact h s ⟨hs.1, hs.2.trans htT.2⟩
      _ = (∫ s in (0 : ℝ)..t, a s) + M * ∫ s in (0 : ℝ)..t, I s := by
          rw [intervalIntegral.integral_add (hai t htT) ((hIi t htT).const_mul M),
            intervalIntegral.integral_const_mul]
      _ ≤ A + M * ∫ s in (0 : ℝ)..t, I s := by linarith
  have hg := AnalysisBase.TimeSpaces.gronwall_integral_le hM
    (hIc.mono (Icc_subset_Icc_right ht₀.2)) hbound t₀ ⟨ht₀.1, le_rfl⟩
  rw [sub_zero] at hg
  calc ψ t₀ ≤ a t₀ + M * I t₀ := h t₀ ht₀
    _ ≤ a t₀ + M * (A * Real.exp (M * t₀)) := by gcongr
    _ = a t₀ + M * Real.exp (M * t₀) * A := by ring

/-! ### Integrals over `[0, t]` -/

/-- An integral against `timeVolume 0 t` is an interval integral over `[0, t] ⊆ ℝ`. -/
private lemma integral_timeVolume_eq_intervalIntegral (t : ℝ≥0) (g : ℝ≥0 → ℝ) :
    ∫ s, g s ∂(timeVolume 0 t) = ∫ r in (0 : ℝ)..t, g r.toNNReal := by
  have h := integral_timeVolume_eq_integral_Icc 0 t (fun r : ℝ ↦ g r.toNNReal)
  simp only [Real.toNNReal_coe, NNReal.coe_zero] at h
  rw [h, intervalIntegral.integral_of_le t.coe_nonneg, integral_Icc_eq_integral_Ioc]

/-- For a nonnegative function, the `ENNReal.ofReal` of the integral is at most the lower
integral of `ENNReal.ofReal`, with no integrability hypothesis. -/
private lemma ofReal_integral_le_lintegral_ofReal {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  have h := enorm_integral_le_lintegral_enorm (μ := μ) f
  rwa [Real.enorm_of_nonneg (integral_nonneg hf),
    lintegral_congr fun a ↦ Real.enorm_of_nonneg (hf a)] at h

/-- **The Cauchy–Schwarz inequality for a finite measure, with lower integrals**:
`(∫ f)² ≤ μ(univ) ∫ f²`, with no integrability hypothesis. Copied from
`AnalysisBase.Stochastic.SDEEstimate`, where it is private. -/
private lemma ofReal_sq_integral_le' {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ENNReal.ofReal ((∫ x, f x ∂μ) ^ 2) ≤ μ Set.univ * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  by_cases h : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ = ∞
  · rcases eq_or_ne μ 0 with rfl | hμ
    · simp
    · rw [h, ENNReal.mul_top (Measure.measure_univ_ne_zero.2 hμ)]
      exact le_top
  · have hint : Integrable (fun x ↦ f x ^ 2) μ :=
      ⟨hf.pow 2, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ sq_nonneg _)).2
        (lt_top_iff_ne_top.2 h)⟩
    calc ENNReal.ofReal ((∫ x, f x ∂μ) ^ 2)
        ≤ ENNReal.ofReal (μ.real Set.univ * ∫ x, f x ^ 2 ∂μ) :=
          ENNReal.ofReal_le_ofReal (AnalysisBase.Lp.sq_integral_le_measureReal_univ_mul hf hint)
      _ = μ Set.univ * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
          rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal,
            ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ sq_nonneg _)]

/-- `(|a| + |b|)² ≤ 2 a² + 2 b²`, in `ℝ≥0∞`. -/
private lemma ofReal_sq_abs_add_le (a b : ℝ) :
    ENNReal.ofReal ((|a| + |b|) ^ 2) ≤ 2 * ENNReal.ofReal (a ^ 2) + 2 * ENNReal.ofReal (b ^ 2) := by
  have h : (|a| + |b|) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  calc ENNReal.ofReal ((|a| + |b|) ^ 2) ≤ ENNReal.ofReal (2 * a ^ 2 + 2 * b ^ 2) :=
        ENNReal.ofReal_le_ofReal h
    _ = 2 * ENNReal.ofReal (a ^ 2) + 2 * ENNReal.ofReal (b ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-! ### The pathwise estimate -/

/-- **The pathwise estimate**: let `x` be a continuous path with
`x_s = x_0 + ∫_0^s f x dr + k_s` for `s ≤ T`, where `|f| ≤ M` on `[0, T]` and `k` is measurable.
Then for `t ≤ T`, `x_t² ≤ 2 a_t² + 2 (M e^{M T})² T ∫_0^T a_s² ds`, with `a = |x_0| + |k|`. -/
private lemma ofReal_sq_le_of_linear {x k f : ℝ≥0 → ℝ} {T : ℝ≥0} {M : ℝ}
    (hx : Continuous x) (hk : Measurable k) (hM : 0 ≤ M) (hfM : ∀ s ≤ T, |f s| ≤ M)
    (hxk : ∀ s ≤ T, x s = x 0 + ∫ r, f r * x r ∂(timeVolume 0 s) + k s) {t : ℝ≥0}
    (ht : t ≤ T) :
    ENNReal.ofReal (x t ^ 2) ≤ 2 * ENNReal.ofReal ((|x 0| + |k t|) ^ 2) +
      2 * ENNReal.ofReal ((M * Real.exp (M * T)) ^ 2) * T *
        ∫⁻ s, ENNReal.ofReal ((|x 0| + |k s|) ^ 2) ∂(timeVolume 0 T) := by
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  have htT : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 ht
  -- `x` is bounded on `[0, T]`
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hx.continuousOn
  have hxL : ∀ s ≤ T, |x s| ≤ L := fun s hs ↦ by
    simpa only [Real.norm_eq_abs] using hL s ⟨zero_le, hs⟩
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hxL 0 zero_le)
  have hae : ∀ s : ℝ≥0, ∀ᵐ r ∂(timeVolume 0 s), r ∈ Icc 0 s := fun s ↦
    ae_restrict_mem measurableSet_Icc
  have hreal : ∀ s : ℝ≥0, (timeVolume 0 s).real univ = s := fun s ↦ by
    rw [measureReal_def, timeVolume_univ, NNReal.coe_zero, sub_zero,
      ENNReal.toReal_ofReal s.coe_nonneg]
  -- the drift integral over `[0, s]` is at most `M ∫_0^s |x|`, and at most `M L T`
  have hdrift : ∀ s ≤ T,
      |∫ r, f r * x r ∂(timeVolume 0 s)| ≤ M * ∫ r, |x r| ∂(timeVolume 0 s) := by
    intro s hs
    have hint : Integrable (fun r ↦ M * |x r|) (timeVolume 0 s) := by
      refine (Integrable.of_bound (continuous_abs.comp hx).aestronglyMeasurable L ?_).const_mul M
      filter_upwards [hae s] with r hr
      simpa only [Function.comp_apply, Real.norm_eq_abs, abs_abs] using hxL r (hr.2.trans hs)
    calc |∫ r, f r * x r ∂(timeVolume 0 s)| ≤ ∫ r, |f r * x r| ∂(timeVolume 0 s) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ r, M * |x r| ∂(timeVolume 0 s) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun r ↦ abs_nonneg _) hint ?_
          filter_upwards [hae s] with r hr
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hfM r (hr.2.trans hs)) (abs_nonneg _)
      _ = M * ∫ r, |x r| ∂(timeVolume 0 s) := integral_const_mul M _
  have hD : ∀ s ≤ T, |∫ r, f r * x r ∂(timeVolume 0 s)| ≤ M * L * T := by
    intro s hs
    have h := norm_integral_le_of_norm_le_const (μ := timeVolume 0 s)
      (f := fun r ↦ f r * x r) (C := M * L) ?_
    · rw [Real.norm_eq_abs, hreal] at h
      exact h.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hs) (mul_nonneg hM hL0))
    · filter_upwards [hae s] with r hr
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hfM r (hr.2.trans hs)) (hxL r (hr.2.trans hs)) (abs_nonneg _) hM
  -- so `k` is bounded on `[0, T]`
  have hkL : ∀ s ≤ T, |k s| ≤ L + L + M * L * T := by
    intro s hs
    obtain ⟨h1a, h1b⟩ := abs_le.1 (hxL s hs)
    obtain ⟨h2a, h2b⟩ := abs_le.1 (hxL 0 zero_le)
    obtain ⟨h3a, h3b⟩ := abs_le.1 (hD s hs)
    have h := hxk s hs
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- Grönwall's inequality for `ψ r = |x r|` with the forcing `a r = |x 0| + |k r|`, on `ℝ`
  have hψi : IntervalIntegrable (fun r : ℝ ↦ |x r.toNNReal|) volume 0 T :=
    (continuous_abs.comp (hx.comp continuous_real_toNNReal)).intervalIntegrable _ _
  have ham : Measurable fun r : ℝ ↦ |x 0| + |k r.toNNReal| :=
    measurable_const.add (continuous_abs.measurable.comp (hk.comp measurable_real_toNNReal))
  have hai : IntervalIntegrable (fun r : ℝ ↦ |x 0| + |k r.toNNReal|) volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
      (IntegrableOn.of_bound measure_Ioc_lt_top ham.aestronglyMeasurable
        (|x 0| + (L + L + M * L * T)) (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    exact hkL _ (Real.toNNReal_le_iff_le_coe.2 hr.2)
  have ha0 : ∀ r ∈ Icc (0 : ℝ) T, 0 ≤ |x 0| + |k r.toNNReal| := fun r _ ↦ by positivity
  have hgr : ∀ r ∈ Icc (0 : ℝ) T,
      |x r.toNNReal| ≤ (|x 0| + |k r.toNNReal|) + M * ∫ q in (0 : ℝ)..r, |x q.toNNReal| := by
    intro r hr
    have hs : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hr.2
    have hI := integral_timeVolume_eq_intervalIntegral r.toNNReal (fun q ↦ |x q|)
    rw [Real.coe_toNNReal r hr.1] at hI
    rw [← hI]
    have h := hxk _ hs
    obtain ⟨h1a, h1b⟩ := abs_le.1 (hdrift _ hs)
    have h2 := neg_abs_le (x 0)
    have h3 := le_abs_self (x 0)
    have h4 := neg_abs_le (k r.toNNReal)
    have h5 := le_abs_self (k r.toNNReal)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hg := le_add_mul_exp_mul_integral_of_le (ψ := fun r ↦ |x r.toNNReal|)
    (a := fun r ↦ |x 0| + |k r.toNNReal|) hM hψi hai ha0 hgr t ⟨t.coe_nonneg, htT⟩
  have hIt : ∫ r in (0 : ℝ)..t, (|x 0| + |k r.toNNReal|) =
      ∫ s, (|x 0| + |k s|) ∂(timeVolume 0 t) :=
    (integral_timeVolume_eq_intervalIntegral t fun s ↦ |x 0| + |k s|).symm
  simp only [Real.toNNReal_coe] at hg
  rw [hIt] at hg
  -- square, and bound the integral by the Cauchy–Schwarz inequality
  set I := ∫ s, (|x 0| + |k s|) ∂(timeVolume 0 t)
  have hI0 : 0 ≤ I := integral_nonneg fun s ↦ by positivity
  have hc0 : 0 ≤ M * Real.exp (M * t) := by positivity
  have hcT : M * Real.exp (M * t) ≤ M * Real.exp (M * T) := by gcongr
  have hmeas : AEStronglyMeasurable (fun s ↦ |x 0| + |k s|) (timeVolume 0 t) :=
    (measurable_const.add (continuous_abs.measurable.comp hk)).aestronglyMeasurable
  have hCS := ofReal_sq_integral_le' hmeas
  have hvol : timeVolume 0 t univ ≤ T := by
    rw [timeVolume_univ, NNReal.coe_zero, sub_zero, ENNReal.ofReal_coe_nnreal]
    exact ENNReal.coe_le_coe.2 ht
  have hlint : ∫⁻ s, ENNReal.ofReal ((|x 0| + |k s|) ^ 2) ∂(timeVolume 0 t) ≤
      ∫⁻ s, ENNReal.ofReal ((|x 0| + |k s|) ^ 2) ∂(timeVolume 0 T) :=
    lintegral_mono' (timeVolume_zero_mono ht) le_rfl
  calc ENNReal.ofReal (x t ^ 2)
      ≤ ENNReal.ofReal ((|(|x 0| + |k t|)| + |M * Real.exp (M * t) * I|) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |x 0| + |k t|),
          abs_of_nonneg (mul_nonneg hc0 hI0), ← sq_abs (x t)]
        exact pow_le_pow_left₀ (abs_nonneg _) hg 2
    _ ≤ 2 * ENNReal.ofReal ((|x 0| + |k t|) ^ 2) +
        2 * ENNReal.ofReal ((M * Real.exp (M * t) * I) ^ 2) := ofReal_sq_abs_add_le _ _
    _ ≤ 2 * ENNReal.ofReal ((|x 0| + |k t|) ^ 2) +
        2 * ENNReal.ofReal ((M * Real.exp (M * T)) ^ 2) * T *
          ∫⁻ s, ENNReal.ofReal ((|x 0| + |k s|) ^ 2) ∂(timeVolume 0 T) := by
        rw [mul_assoc (2 * _), mul_assoc 2]
        gcongr 2 * ENNReal.ofReal ((|x 0| + |k t|) ^ 2) + 2 * ?_
        rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
        gcongr ?_ * ?_
        · exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hc0 hcT 2)
        · exact hCS.trans (mul_le_mul' hvol hlint)

/-! ### The noise part -/

/-- The noise part `X_s - X_0 - ∫_0^s F X dr` of a process `X` with drift `F X`, for `s ≤ T`. The
time integral is taken over `[0, T]` against the indicator of `[0, s]`, so that the noise part is
jointly measurable in `(s, ω)`. -/
private noncomputable def noisePart {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (F : ℝ≥0 → ℝ) (T s : ℝ≥0)
    (ω : Ω) : ℝ :=
  X s ω - X 0 ω - ∫ r, (Icc 0 s).indicator (fun r ↦ F r * X r ω) r ∂(timeVolume 0 T)

/-- For `s ≤ T`, the noise part is `X_s - X_0 - ∫_0^s F X dr`. -/
private lemma noisePart_eq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (F : ℝ≥0 → ℝ) {s T : ℝ≥0}
    (hs : s ≤ T) (ω : Ω) :
    noisePart X F T s ω = X s ω - X 0 ω - ∫ r, F r * X r ω ∂(timeVolume 0 s) := by
  rw [noisePart, timeVolume_eq_restrict le_rfl hs, integral_indicator measurableSet_Icc]

/-- The noise part is jointly measurable. -/
private lemma measurable_noisePart {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : ℝ≥0 → Ω → ℝ}
    {F : ℝ≥0 → ℝ} (hX : Measurable (Function.uncurry X)) (hF : Measurable F) (T : ℝ≥0) :
    Measurable (Function.uncurry (noisePart X F T)) := by
  have h0 : Measurable fun p : ℝ≥0 × Ω ↦ X 0 p.2 :=
    hX.comp (measurable_const.prodMk measurable_snd)
  have hset : MeasurableSet {q : (ℝ≥0 × Ω) × ℝ≥0 | q.2 ≤ q.1.1} :=
    measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)
  have hfun : Measurable fun q : (ℝ≥0 × Ω) × ℝ≥0 ↦ F q.2 * X q.2 q.1.2 :=
    (hF.comp measurable_snd).mul
      (hX.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hg : StronglyMeasurable (Function.uncurry fun (p : ℝ≥0 × Ω) (r : ℝ≥0) ↦
      (Icc 0 p.1).indicator (fun r ↦ F r * X r p.2) r) := by
    refine Measurable.stronglyMeasurable ?_
    convert hfun.indicator hset using 1
    funext q
    simp only [Function.uncurry, Set.indicator_apply, Set.mem_Icc, zero_le, true_and,
      Set.mem_ofPred_eq]
  have hI := (hg.integral_prod_right (ν := timeVolume 0 T)).measurable
  exact (hX.sub h0).sub hI

/-- **The second moment of the noise part**: for `s ≤ T` the noise part is almost surely the Itô
integral `∫_0^s C dB`, so by the Itô isometry `E[K_s²] = ∫_0^s C² dr ≤ M² T`. -/
private lemma lintegral_noisePart_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X B : ℝ≥0 → Ω → ℝ} {F C : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (hB : IsFilteredPreBrownianReal B ℱ P)
    (hX : IsContinuousItoProcess X (fun t ω ↦ F t * X t ω) (fun t _ ↦ C t) B ℱ P)
    (hC : Measurable C) {T : ℝ≥0} {M : ℝ} (hCM : ∀ t ≤ T, |C t| ≤ M) {s : ℝ≥0} (hs : s ≤ T) :
    ∫⁻ ω, ENNReal.ofReal (noisePart X F T s ω ^ 2) ∂P ≤ ENNReal.ofReal (M ^ 2 * T) := by
  have hae_s : ∀ᵐ r ∂(timeVolume 0 s), r ∈ Icc 0 s := ae_restrict_mem measurableSet_Icc
  -- the deterministic integrand `C` is in `V(0, s)`
  have hCs : MemLp C 2 (timeVolume 0 s) := by
    refine MemLp.of_bound hC.aestronglyMeasurable M ?_
    filter_upwards [hae_s] with r hr
    rw [Real.norm_eq_abs]
    exact hCM r (hr.2.trans hs)
  have hfm : Measurable (Function.uncurry fun (t : ℝ≥0) (_ : Ω) ↦ C t) := hC.comp measurable_fst
  have hfa : Adapted ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ C t) := fun _ ↦ measurable_const
  have hf2 : MemLp (Function.uncurry fun (t : ℝ≥0) (_ : Ω) ↦ C t) 2 ((timeVolume 0 s).prod P) :=
    hCs.comp_measurePreserving measurePreserving_fst
  -- the noise part is almost surely the Itô integral `∫_0^s C dB`
  have hae : (fun ω ↦ noisePart X F T s ω) =ᵐ[P] itoIntegral B ℱ P 0 s (fun t _ ↦ C t) := by
    filter_upwards [hX.ae_eq s, itoIntegralW_ae_eq_itoIntegral hB zero_le hfm hfa hf2]
      with ω h1 h2
    rw [noisePart_eq X F hs ω, h1, ← h2]
    ring
  have hint : Integrable (fun ω ↦ itoIntegral B ℱ P 0 s (fun t _ ↦ C t) ω ^ 2) P :=
    (Lp.memLp _).integrable_sq
  have hreal : (timeVolume 0 s).real univ = s := by
    rw [measureReal_def, timeVolume_univ, NNReal.coe_zero, sub_zero,
      ENNReal.toReal_ofReal s.coe_nonneg]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hCM 0 zero_le)
  calc ∫⁻ ω, ENNReal.ofReal (noisePart X F T s ω ^ 2) ∂P
      = ∫⁻ ω, ENNReal.ofReal (itoIntegral B ℱ P 0 s (fun t _ ↦ C t) ω ^ 2) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with ω hω
        rw [hω]
    _ = ENNReal.ofReal (∫ t, C t ^ 2 ∂(timeVolume 0 s)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω ↦ sq_nonneg _),
          integral_sq_itoIntegral hB hfm hfa hf2]
        simp
    _ ≤ ENNReal.ofReal (M ^ 2 * T) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h := norm_integral_le_of_norm_le_const (μ := timeVolume 0 s)
          (f := fun t ↦ C t ^ 2) (C := M ^ 2) ?_
        · rw [hreal] at h
          calc ∫ t, C t ^ 2 ∂(timeVolume 0 s) ≤ ‖∫ t, C t ^ 2 ∂(timeVolume 0 s)‖ :=
                Real.le_norm_self _
            _ ≤ M ^ 2 * s := h
            _ ≤ M ^ 2 * T := by gcongr
        · filter_upwards [hae_s] with r hr
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hCM r (hr.2.trans hs)) 2

/-! ### Second moments -/

/-- The second moments `E[X_t²]`, as lower integrals, are bounded on `[0, T]`. -/
private lemma exists_lintegral_sq_le_of_linear {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X B : ℝ≥0 → Ω → ℝ} {F C : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (hB : IsFilteredPreBrownianReal B ℱ P)
    (hX : IsContinuousItoProcess X (fun t ω ↦ F t * X t ω) (fun t _ ↦ C t) B ℱ P)
    (hF : Measurable F) (hC : Measurable C)
    (hbdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, |F t| ≤ M ∧ |C t| ≤ M)
    (hX0 : MemLp (X 0) 2 P) (T : ℝ≥0) :
    ∃ R : ℝ≥0∞, R ≠ ∞ ∧ ∀ t ≤ T, ∫⁻ ω, ENNReal.ofReal (X t ω ^ 2) ∂P ≤ R := by
  obtain ⟨M, hM⟩ := hbdd T
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 zero_le).1
  have hKm : Measurable (Function.uncurry (noisePart X F T)) :=
    measurable_noisePart hX.measurable hF T
  have hX0m : Measurable (X 0) := hX.measurable.comp measurable_prodMk_left
  -- the second moment of `X_0`
  set E0 := ∫⁻ ω, ENNReal.ofReal (X 0 ω ^ 2) ∂P
  have hE0 : E0 ≠ ∞ := hX0.integrable_sq.lintegral_lt_top.ne
  -- the second moments of `a_s = |X_0| + |K_s|` are bounded on `[0, T]`
  set A := 2 * E0 + 2 * ENNReal.ofReal (M ^ 2 * T) with hAdef
  have hA : A ≠ ∞ := by
    rw [hAdef]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hE0,
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top⟩
  have haA : ∀ s ≤ T, ∫⁻ ω, ENNReal.ofReal ((|X 0 ω| + |noisePart X F T s ω|) ^ 2) ∂P ≤ A := by
    intro s hs
    have hKs : Measurable (noisePart X F T s) := hKm.comp measurable_prodMk_left
    have h0 : Measurable fun ω ↦ 2 * ENNReal.ofReal (X 0 ω ^ 2) :=
      ((hX0m.pow_const 2).ennreal_ofReal).const_mul 2
    calc ∫⁻ ω, ENNReal.ofReal ((|X 0 ω| + |noisePart X F T s ω|) ^ 2) ∂P
        ≤ ∫⁻ ω, (2 * ENNReal.ofReal (X 0 ω ^ 2) +
            2 * ENNReal.ofReal (noisePart X F T s ω ^ 2)) ∂P :=
          lintegral_mono fun ω ↦ ofReal_sq_abs_add_le _ _
      _ = 2 * E0 + 2 * ∫⁻ ω, ENNReal.ofReal (noisePart X F T s ω ^ 2) ∂P := by
          rw [lintegral_add_left h0, lintegral_const_mul _ (hX0m.pow_const 2).ennreal_ofReal,
            lintegral_const_mul _ (hKs.pow_const 2).ennreal_ofReal]
      _ ≤ A := by
          rw [hAdef]
          gcongr
          exact lintegral_noisePart_sq_le hB hX hC (fun t ht ↦ (hM t ht).2) hs
  -- joint measurability, for Tonelli's theorem
  have hjoint : Measurable fun p : Ω × ℝ≥0 ↦
      ENNReal.ofReal ((|X 0 p.1| + |noisePart X F T p.2 p.1|) ^ 2) := by
    have h1 : Measurable fun p : Ω × ℝ≥0 ↦ noisePart X F T p.2 p.1 := hKm.comp measurable_swap
    exact (((continuous_abs.measurable.comp (hX0m.comp measurable_fst)).add
      (continuous_abs.measurable.comp h1)).pow_const 2).ennreal_ofReal
  have hJm : Measurable fun ω ↦
      ∫⁻ s, ENNReal.ofReal ((|X 0 ω| + |noisePart X F T s ω|) ^ 2) ∂(timeVolume 0 T) :=
    hjoint.lintegral_prod_right'
  have hJ : ∫⁻ ω, ∫⁻ s, ENNReal.ofReal ((|X 0 ω| + |noisePart X F T s ω|) ^ 2)
      ∂(timeVolume 0 T) ∂P ≤ A * T := by
    rw [lintegral_lintegral_swap hjoint.aemeasurable]
    calc ∫⁻ s, ∫⁻ ω, ENNReal.ofReal ((|X 0 ω| + |noisePart X F T s ω|) ^ 2) ∂P
          ∂(timeVolume 0 T)
        ≤ ∫⁻ _, A ∂(timeVolume 0 T) := by
          refine lintegral_mono_ae ?_
          filter_upwards [(ae_restrict_mem measurableSet_Icc :
            ∀ᵐ s ∂(timeVolume 0 T), s ∈ Icc 0 T)] with s hs
          exact haA s hs.2
      _ = A * T := by
          rw [lintegral_const, timeVolume_univ, NNReal.coe_zero, sub_zero,
            ENNReal.ofReal_coe_nnreal]
  -- the pathwise estimate, along almost every (continuous) path
  set c := ENNReal.ofReal ((M * Real.exp (M * T)) ^ 2)
  refine ⟨2 * A + 2 * c * T * (A * T), ?_, fun t ht ↦ ?_⟩
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hA,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        ENNReal.ofReal_ne_top) ENNReal.coe_ne_top) (ENNReal.mul_ne_top hA ENNReal.coe_ne_top)⟩
  have hpath : ∀ᵐ ω ∂P, ENNReal.ofReal (X t ω ^ 2) ≤
      2 * ENNReal.ofReal ((|X 0 ω| + |noisePart X F T t ω|) ^ 2) + 2 * c * T *
        ∫⁻ s, ENNReal.ofReal ((|X 0 ω| + |noisePart X F T s ω|) ^ 2) ∂(timeVolume 0 T) := by
    filter_upwards [hX.ae_continuous] with ω hω
    refine ofReal_sq_le_of_linear (x := fun t ↦ X t ω) (k := fun s ↦ noisePart X F T s ω)
      (f := F) hω (hKm.comp measurable_prodMk_right) hM0 (fun s hs ↦ (hM s hs).1)
      (fun s hs ↦ ?_) ht
    rw [noisePart_eq X F hs ω]
    ring
  have hat : Measurable fun ω ↦ ENNReal.ofReal ((|X 0 ω| + |noisePart X F T t ω|) ^ 2) :=
    hjoint.comp (measurable_id.prodMk measurable_const)
  calc ∫⁻ ω, ENNReal.ofReal (X t ω ^ 2) ∂P
      ≤ ∫⁻ ω, (2 * ENNReal.ofReal ((|X 0 ω| + |noisePart X F T t ω|) ^ 2) + 2 * c * T *
          ∫⁻ s, ENNReal.ofReal ((|X 0 ω| + |noisePart X F T s ω|) ^ 2) ∂(timeVolume 0 T)) ∂P :=
        lintegral_mono_ae hpath
    _ = 2 * ∫⁻ ω, ENNReal.ofReal ((|X 0 ω| + |noisePart X F T t ω|) ^ 2) ∂P + 2 * c * T *
          ∫⁻ ω, ∫⁻ s, ENNReal.ofReal ((|X 0 ω| + |noisePart X F T s ω|) ^ 2)
            ∂(timeVolume 0 T) ∂P := by
        rw [lintegral_add_left (hat.const_mul 2), lintegral_const_mul _ hat,
          lintegral_const_mul _ hJm]
    _ ≤ 2 * A + 2 * c * T * (A * T) := by
        gcongr
        exact haA t ht

/-- **Second moments of a linear equation with additive noise** (groundwork for Øksendal,
Lemma 6.2.3): let `X` be a continuous Itô process `dX_t = F(t) X_t dt + C(t) dB_t` for a Brownian
motion `B` for `ℱ`, with `F` and `C` measurable and bounded on bounded intervals, and
`X_0 ∈ L²(P)`. Then on each interval `[0, T]`, every `X_t` is in `L²(P)` and `E[X_t²]` is
bounded. -/
theorem IsContinuousItoProcess.memLp_two_of_linear {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X B : ℝ≥0 → Ω → ℝ} {F C : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (hB : IsFilteredPreBrownianReal B ℱ P)
    (hX : IsContinuousItoProcess X (fun t ω ↦ F t * X t ω) (fun t _ ↦ C t) B ℱ P)
    (hF : Measurable F) (hC : Measurable C)
    (hbdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, |F t| ≤ M ∧ |C t| ≤ M)
    (hX0 : MemLp (X 0) 2 P) (T : ℝ≥0) :
    ∃ R : ℝ, ∀ t ≤ T, MemLp (X t) 2 P ∧ ∫ ω, X t ω ^ 2 ∂P ≤ R := by
  obtain ⟨R, hR, hle⟩ := exists_lintegral_sq_le_of_linear hB hX hF hC hbdd hX0 T
  refine ⟨R.toReal, fun t ht ↦ ?_⟩
  have hXm : Measurable (X t) := hX.measurable.comp measurable_prodMk_left
  have hint : Integrable (fun ω ↦ X t ω ^ 2) P :=
    ⟨(hXm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ sq_nonneg _)).2
        ((hle t ht).trans_lt hR.lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq hXm.aestronglyMeasurable).2 hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ sq_nonneg _)
    (hXm.pow_const 2).aestronglyMeasurable]
  exact ENNReal.toReal_mono hR (hle t ht)

/-- **A linear equation with additive noise is square integrable on `[0, T] × Ω`**: under the
hypotheses of `IsContinuousItoProcess.memLp_two_of_linear`, `(t, ω) ↦ X_t(ω)` is in `L²` for
the product of Lebesgue measure on `[0, T]` and `P`. -/
theorem IsContinuousItoProcess.memLp_uncurry_of_linear {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X B : ℝ≥0 → Ω → ℝ} {F C : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (hB : IsFilteredPreBrownianReal B ℱ P)
    (hX : IsContinuousItoProcess X (fun t ω ↦ F t * X t ω) (fun t _ ↦ C t) B ℱ P)
    (hF : Measurable F) (hC : Measurable C)
    (hbdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, |F t| ≤ M ∧ |C t| ≤ M)
    (hX0 : MemLp (X 0) 2 P) (T : ℝ≥0) :
    MemLp (Function.uncurry X) 2 ((timeVolume 0 T).prod P) := by
  obtain ⟨R, hR, hle⟩ := exists_lintegral_sq_le_of_linear hB hX hF hC hbdd hX0 T
  have hm := hX.measurable
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ sq_nonneg _),
    lintegral_prod _ (hm.pow_const 2).ennreal_ofReal.aemeasurable]
  calc ∫⁻ s, ∫⁻ ω, ENNReal.ofReal (Function.uncurry X (s, ω) ^ 2) ∂P ∂(timeVolume 0 T)
      ≤ ∫⁻ _, R ∂(timeVolume 0 T) := by
        refine lintegral_mono_ae ?_
        filter_upwards [(ae_restrict_mem measurableSet_Icc :
          ∀ᵐ s ∂(timeVolume 0 T), s ∈ Icc 0 T)] with s hs
        exact hle s hs.2
    _ = R * timeVolume 0 T univ := lintegral_const R
    _ < ∞ := ENNReal.mul_lt_top hR.lt_top (measure_lt_top _ _)

end AnalysisBase.Stochastic
