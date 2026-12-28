/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.ConvexSobolevInequality

/-!
# The translation estimate for `W^{1,p}(E)`

For `1 ≤ p < ∞` and `(F, G) ∈ W^{1,p}(E)` (weak gradient `G`) one has, for every `v : E`,
`‖F(· + v) - F‖_{L^p} ≤ ‖v‖ ‖G‖_{L^p}`.

* `eLpNorm_translate_sub_le_of_contDiff`: the `C¹` case, by the fundamental theorem of calculus
  along the segment `[x, x + v]` and Jensen's inequality for the probability measure on `(0, 1]`.
* `eLpNorm_translate_sub_le`: the general case, by mollification
  (`tendsto_mollify`), as in `eLpNorm_le_of_memW1pOn_univ`.
-/

open MeasureTheory Filter Set Topology Metric ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution

namespace AnalysisBase.Sobolev.OpenWeak

noncomputable section

set_option linter.unusedSectionVars false

section Translation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem probability_rpow_lintegral_le' {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : α → ℝ≥0∞} (hf : AEMeasurable f ν)
    {q : ℝ} (hq : 1 ≤ q) : (∫⁻ x, f x ∂ν) ^ q ≤ ∫⁻ x, f x ^ q ∂ν := by
  rcases eq_or_lt_of_le hq with rfl | hq; · simp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν
    (Real.HolderConjugate.conjExponent hq) hf (f := f) (g := fun _ => 1) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  simpa only [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (zero_lt_one.trans hq).ne',
    ENNReal.rpow_one] using ENNReal.rpow_le_rpow h (zero_lt_one.trans hq).le

private theorem enorm_clm_apply_le (A : E →L[ℝ] ℝ) (v : E) : ‖A v‖ₑ ≤ ‖A‖ₑ * ‖v‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (A.le_opNorm v)

/-- The probability measure on `(0, 1]` used for the segment integral. -/
private abbrev seg : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

private instance : IsProbabilityMeasure seg := ⟨by simp [seg]⟩

/-- **Pointwise estimate along a segment** for a `C¹` function. -/
private theorem enorm_translate_sub_le {F : E → ℝ} (hF : ContDiff ℝ 1 F) (x v : E) :
    ‖F (x + v) - F x‖ₑ ≤ ‖v‖ₑ * ∫⁻ t, ‖fderiv ℝ F (x + t • v)‖ₑ ∂seg := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => F (x + s • v)) (fderiv ℝ F (x + t • v) v) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have h2 := (hF.differentiable one_ne_zero (x + t • v)).hasFDerivAt.comp_hasDerivAt t h1
    exact h2
  have hc : Continuous fun t : ℝ => fderiv ℝ F (x + t • v) v :=
    ((hF.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hd t) (hc.intervalIntegrable 0 1)
  simp only [one_smul, zero_smul, add_zero] at hftc
  rw [← hftc, intervalIntegral.integral_of_le zero_le_one]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc ∫⁻ t, ‖fderiv ℝ F (x + t • v) v‖ₑ ∂seg
      ≤ ∫⁻ t, ‖v‖ₑ * ‖fderiv ℝ F (x + t • v)‖ₑ ∂seg :=
        lintegral_mono fun t => by rw [mul_comm]; exact enorm_clm_apply_le _ _
    _ = ‖v‖ₑ * ∫⁻ t, ‖fderiv ℝ F (x + t • v)‖ₑ ∂seg := by
        rw [lintegral_const_mul']
        exact enorm_ne_top

/-- **The translation estimate for `C¹` functions** (in the form of `L^p` integrals). -/
private theorem lintegral_translate_sub_le {F : E → ℝ} (hF : ContDiff ℝ 1 F) (v : E) {r : ℝ}
    (hr : 1 ≤ r) :
    ∫⁻ x, ‖F (x + v) - F x‖ₑ ^ r ∂μ ≤ ‖v‖ₑ ^ r * ∫⁻ x, ‖fderiv ℝ F x‖ₑ ^ r ∂μ := by
  have hDm : Continuous fun x => fderiv ℝ F x := hF.continuous_fderiv (by simp)
  have hmeas : Measurable fun q : E × ℝ => ‖fderiv ℝ F (q.1 + q.2 • v)‖ₑ ^ r := by
    refine Measurable.pow_const ?_ r
    exact (hDm.comp (continuous_fst.add (continuous_snd.smul continuous_const))).enorm.measurable
  calc ∫⁻ x, ‖F (x + v) - F x‖ₑ ^ r ∂μ
      ≤ ∫⁻ x, ‖v‖ₑ ^ r * ∫⁻ t, ‖fderiv ℝ F (x + t • v)‖ₑ ^ r ∂seg ∂μ := by
        refine lintegral_mono fun x => ?_
        calc ‖F (x + v) - F x‖ₑ ^ r
            ≤ (‖v‖ₑ * ∫⁻ t, ‖fderiv ℝ F (x + t • v)‖ₑ ∂seg) ^ r :=
              ENNReal.rpow_le_rpow (enorm_translate_sub_le hF x v) (by linarith)
          _ = ‖v‖ₑ ^ r * (∫⁻ t, ‖fderiv ℝ F (x + t • v)‖ₑ ∂seg) ^ r :=
              ENNReal.mul_rpow_of_nonneg _ _ (by linarith)
          _ ≤ ‖v‖ₑ ^ r * ∫⁻ t, ‖fderiv ℝ F (x + t • v)‖ₑ ^ r ∂seg := by
              refine mul_le_mul' le_rfl (probability_rpow_lintegral_le' ?_ hr)
              exact (hDm.comp (continuous_const.add
                (continuous_id.smul continuous_const))).enorm.measurable.aemeasurable
    _ = ‖v‖ₑ ^ r * ∫⁻ x, ∫⁻ t, ‖fderiv ℝ F (x + t • v)‖ₑ ^ r ∂seg ∂μ := by
        rw [lintegral_const_mul']
        exact ENNReal.rpow_ne_top_of_nonneg (by linarith) enorm_ne_top
    _ = ‖v‖ₑ ^ r * ∫⁻ t, ∫⁻ x, ‖fderiv ℝ F (x + t • v)‖ₑ ^ r ∂μ ∂seg := by
        rw [lintegral_lintegral_swap hmeas.aemeasurable]
    _ = ‖v‖ₑ ^ r * ∫⁻ x, ‖fderiv ℝ F x‖ₑ ^ r ∂μ := by
        congr 1
        have : ∀ t : ℝ, ∫⁻ x, ‖fderiv ℝ F (x + t • v)‖ₑ ^ r ∂μ = ∫⁻ x, ‖fderiv ℝ F x‖ₑ ^ r ∂μ :=
          fun t => lintegral_add_right_eq_self (fun x => ‖fderiv ℝ F x‖ₑ ^ r) (t • v)
        simp [this]

/-- **The translation estimate for `C¹` functions.** -/
theorem eLpNorm_translate_sub_le_of_contDiff {F : E → ℝ} (hF : ContDiff ℝ 1 F) (v : E)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (fun x => F (x + v) - F x) p μ ≤ ‖v‖ₑ * eLpNorm (fun x => fderiv ℝ F x) p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hpt hp
    simpa using this
  have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr
  have hDm : Continuous fun x => fderiv ℝ F x := hF.continuous_fderiv (by simp)
  have hΔ : Continuous fun x => F (x + v) - F x :=
    (hF.continuous.comp (continuous_id.add continuous_const)).sub hF.continuous
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hΔ.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hDm.aestronglyMeasurable]
  calc (∫⁻ x, ‖F (x + v) - F x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (‖v‖ₑ ^ p.toReal * ∫⁻ x, ‖fderiv ℝ F x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (lintegral_translate_sub_le hF v hr) (by positivity)
    _ = ‖v‖ₑ * (∫⁻ x, ‖fderiv ℝ F x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

/-- **The translation estimate on the whole space.** If `(F, G) ∈ W^{1,p}(E)`, `1 ≤ p < ∞`, then
`‖F(· + v) - F‖_{L^p} ≤ ‖v‖ ‖G‖_{L^p}`. The proof mollifies `F` and passes to the limit in the
`C¹` estimate `eLpNorm_translate_sub_le_of_contDiff`. -/
theorem eLpNorm_translate_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {F : E → ℝ}
    {G : E → E →L[ℝ] ℝ} (hW : MemW1pOn μ univ p F G) (v : E) :
    eLpNorm (fun x => F (x + v) - F x) p μ ≤ ‖v‖ₑ * eLpNorm G p μ := by
  obtain ⟨hFm, hGm, hweak⟩ := hW
  rw [Measure.restrict_univ] at hFm hGm
  have hFm1 : MemLp (fun x => (1 : ℝ) * F x) p μ := by simpa using hFm
  have hgv : ∀ v, MemLp (fun x => (1 : ℝ) * G x v) p μ := fun v => by
    simpa using memLp_apply_of_memLp hGm v
  obtain ⟨hsm, -, hF1, hG1⟩ := tendsto_mollify (U := univ) (V := univ) hweak MeasurableSet.univ
    (δ := 1) one_pos (χ := fun _ => (1 : ℝ)) (fun _ _ _ _ => rfl) (fun _ _ => mem_univ _) hp
    hpt hFm1 hgv
  simp only [Measure.restrict_univ] at hF1 hG1
  set Fn : ℕ → E → ℝ := fun n => mol μ n ⋆[lsmul ℝ ℝ, μ] fun y => (1 : ℝ) * F y with hFn
  have hmeas : ∀ n, AEStronglyMeasurable (fun x => fderiv ℝ (Fn n) x - G x) μ := fun n =>
    ((((hsm n).continuous_fderiv (by simp)).aestronglyMeasurable)).sub hGm.aestronglyMeasurable
  have hDG := tendsto_eLpNorm_sub_of_apply hp hmeas fun i => hG1 (Module.finBasis ℝ E i)
  have hFc : ∀ n, AEStronglyMeasurable (Fn n) μ := fun n =>
    ((hsm n).continuous).aestronglyMeasurable
  have hFconv : Tendsto (fun n => eLpNorm (Fn n - F) p μ) atTop (𝓝 0) := hF1
  have hstep : ∀ n, eLpNorm (fun x => F (x + v) - F x) p μ ≤
      eLpNorm (Fn n - F) p μ + ‖v‖ₑ * (eLpNorm G p μ +
        eLpNorm (fun x => fderiv ℝ (Fn n) x - G x) p μ) + eLpNorm (Fn n - F) p μ := by
    intro n
    have e1 : (fun x => F (x + v) - F x) = fun x =>
        (F (x + v) - Fn n (x + v)) + ((Fn n (x + v) - Fn n x) + (Fn n x - F x)) := by
      funext x; ring
    have hsh1 : eLpNorm (fun x => F (x + v) - Fn n (x + v)) p μ = eLpNorm (Fn n - F) p μ := by
      have := eLpNorm_comp_measurePreserving (p := p)
        (g := fun x => F x - Fn n x) (hFm.aestronglyMeasurable.sub (hFc n))
        (measurePreserving_add_right μ v)
      exact this.trans (eLpNorm_sub_comm F (Fn n) p μ)
    have hDn : eLpNorm (fun x => fderiv ℝ (Fn n) x) p μ ≤
        eLpNorm G p μ + eLpNorm (fun x => fderiv ℝ (Fn n) x - G x) p μ := by
      have := eLpNorm_add_le (f := G) (g := fun x => fderiv ℝ (Fn n) x - G x) (μ := μ)
        (p := p) hp
      refine le_trans (le_of_eq ?_) this
      congr 1
      funext x
      simp
    calc eLpNorm (fun x => F (x + v) - F x) p μ
        = eLpNorm (fun x => (F (x + v) - Fn n (x + v)) +
          ((Fn n (x + v) - Fn n x) + (Fn n x - F x))) p μ := by rw [e1]
      _ ≤ eLpNorm (fun x => F (x + v) - Fn n (x + v)) p μ +
          eLpNorm (fun x => (Fn n (x + v) - Fn n x) + (Fn n x - F x)) p μ :=
        eLpNorm_add_le hp
      _ ≤ eLpNorm (fun x => F (x + v) - Fn n (x + v)) p μ +
          (eLpNorm (fun x => Fn n (x + v) - Fn n x) p μ + eLpNorm (Fn n - F) p μ) :=
        add_le_add le_rfl (eLpNorm_add_le hp)
      _ ≤ eLpNorm (Fn n - F) p μ + (‖v‖ₑ * (eLpNorm G p μ +
          eLpNorm (fun x => fderiv ℝ (Fn n) x - G x) p μ) + eLpNorm (Fn n - F) p μ) := by
        rw [hsh1]
        refine add_le_add le_rfl (add_le_add ?_ le_rfl)
        exact (eLpNorm_translate_sub_le_of_contDiff ((hsm n).of_le (by simp)) v hp hpt).trans
          (mul_le_mul' le_rfl hDn)
      _ = _ := by ring
  have hlim : Tendsto (fun n => eLpNorm (Fn n - F) p μ + ‖v‖ₑ * (eLpNorm G p μ +
      eLpNorm (fun x => fderiv ℝ (Fn n) x - G x) p μ) + eLpNorm (Fn n - F) p μ) atTop
      (𝓝 (0 + ‖v‖ₑ * (eLpNorm G p μ + 0) + 0)) :=
    (hFconv.add (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hDG)
      (Or.inr enorm_ne_top))).add hFconv
  simp only [add_zero, zero_add] at hlim
  exact ge_of_tendsto' hlim hstep

end Translation

end

end AnalysisBase.Sobolev.OpenWeak
