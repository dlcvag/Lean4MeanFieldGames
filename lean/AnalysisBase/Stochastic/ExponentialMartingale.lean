/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.DoobMaximal
import AnalysisBase.Stochastic.FilteredBrownianMotion

/-!
# The exponential martingale of Brownian motion

For a real Brownian motion `B` for a filtration `ℱ` and a real `c`, the process
`Z_t = exp (c B_t - c² t / 2)` is a martingale: `Z_t = Z_s exp (c (B_t - B_s) - c² (t - s) / 2)`,
the first factor is `ℱ_s`-measurable, and the second is independent of `ℱ_s` with mean `1`, by
the moment generating function of the centred Gaussian `B_t - B_s` of variance `t - s`. Doob's
inequality with `p = 1` then bounds the probability that `B` crosses the line `c s / 2 + β`
before time `T` by `e^{-c β}`, the estimate behind the upper half of the law of the iterated
logarithm (Øksendal, *Stochastic Differential Equations*, Theorem 5.1.2).

## Main results

* `AnalysisBase.Stochastic.IsFilteredPreBrownianReal.martingale_exp`: `exp (c B_t - c² t / 2)` is
  a martingale.
* `AnalysisBase.Stochastic.IsFilteredPreBrownianReal.measure_exists_ge_le`: for `c > 0`,
  `P[∃ s ≤ T, B_s ≥ c s / 2 + β] ≤ e^{-c β}`, when the paths of `B` are continuous almost surely.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- For a centred Gaussian `X` and reals `c`, `a`, the variable `exp (c X - a)` is integrable. -/
private lemma integrable_exp_mul_sub_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (c a : ℝ) :
    Integrable (fun ω ↦ Real.exp (c * X ω - a)) P := by
  have h : Integrable (fun ω ↦ Real.exp (c * X ω)) P := by
    rw [← mgf_pos_iff, mgf_gaussianReal hX]
    exact Real.exp_pos _
  exact (h.div_const (Real.exp a)).congr (ae_of_all _ fun ω ↦ (Real.exp_sub _ _).symm)

/-- For a centred Gaussian `X` of variance `v` and a real `c`, `E[exp (c X - c² v / 2)] = 1`. -/
private lemma integral_exp_mul_sub_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (c : ℝ) :
    ∫ ω, Real.exp (c * X ω - c ^ 2 * (v : ℝ) / 2) ∂P = 1 := by
  simp_rw [Real.exp_sub]
  rw [integral_div]
  have h := mgf_gaussianReal hX c
  simp only [mgf] at h
  rw [h, div_eq_one_iff_eq (Real.exp_pos _).ne']
  congr 1
  ring

/-- **The exponential martingale**: for a real Brownian motion `B` for a filtration `ℱ` and a real
`c`, the process `exp (c B_t - c² t / 2)` is a martingale for `ℱ`. -/
theorem IsFilteredPreBrownianReal.martingale_exp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (c : ℝ) :
    Martingale (fun t ω ↦ Real.exp (c * B t ω - c ^ 2 * (t : ℝ) / 2)) ℱ P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  refine ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩
  · exact (Real.measurable_exp.comp (((hB.adapted t).const_mul c).sub_const _)).stronglyMeasurable
  -- `Z_t = Z_s · exp (c (B_t - B_s) - c² (t - s) / 2)`
  have hfac : (fun ω ↦ Real.exp (c * B t ω - c ^ 2 * (t : ℝ) / 2)) =
      (fun ω ↦ Real.exp (c * B s ω - c ^ 2 * (s : ℝ) / 2)) *
        fun ω ↦ Real.exp (c * (B t ω - B s ω) - c ^ 2 * ((t : ℝ) - s) / 2) := by
    ext ω
    simp only [Pi.mul_apply, ← Real.exp_add]
    ring_nf
  -- the increment is a centred Gaussian of variance `t - s`
  have hlaw := hB.hasLaw_sub t s
  have hv : ((nndist t.1 s.1 : ℝ≥0) : ℝ) = (t : ℝ) - s := by
    rw [coe_nndist, Real.dist_eq]
    exact abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))
  have hWint : Integrable
      (fun ω ↦ Real.exp (c * (B t ω - B s ω) - c ^ 2 * ((t : ℝ) - s) / 2)) P :=
    integrable_exp_mul_sub_of_hasLaw hlaw c _
  have hWE : ∫ ω, Real.exp (c * (B t ω - B s ω) - c ^ 2 * ((t : ℝ) - s) / 2) ∂P = 1 := by
    have h := integral_exp_mul_sub_of_hasLaw hlaw c
    rw [hv] at h
    exact h
  have hZs : StronglyMeasurable[ℱ s] fun ω ↦ Real.exp (c * B s ω - c ^ 2 * (s : ℝ) / 2) :=
    (Real.measurable_exp.comp (((hB.adapted s).const_mul c).sub_const _)).stronglyMeasurable
  have hZt : Integrable ((fun ω ↦ Real.exp (c * B s ω - c ^ 2 * (s : ℝ) / 2)) *
      fun ω ↦ Real.exp (c * (B t ω - B s ω) - c ^ 2 * ((t : ℝ) - s) / 2)) P := by
    rw [← hfac]
    exact integrable_exp_mul_sub_of_hasLaw (hB.hasLaw_eval t) c _
  change P[fun ω ↦ Real.exp (c * B t ω - c ^ 2 * (t : ℝ) / 2) | ℱ s] =ᵐ[P]
    fun ω ↦ Real.exp (c * B s ω - c ^ 2 * (s : ℝ) / 2)
  rw [hfac]
  refine (condExp_mul_of_stronglyMeasurable_left hZs hZt hWint).trans ?_
  have hg : Measurable fun x : ℝ ↦ Real.exp (c * x - c ^ 2 * ((t : ℝ) - s) / 2) := by fun_prop
  filter_upwards [hB.condExp_comp_sub hst hg] with ω hω
  simp only [Pi.mul_apply]
  rw [hω, hWE, mul_one]

/-- **Doob's inequality for the exponential martingale**: for a real Brownian motion `B` for a
filtration `ℱ`, with continuous paths almost surely, `c > 0`, `β` and `T`, the probability that
`B_s ≥ c s / 2 + β` for some `s ≤ T` is at most `e^{-c β}`. -/
theorem IsFilteredPreBrownianReal.measure_exists_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {c : ℝ} (hc : 0 < c) (β : ℝ) (T : ℝ≥0) :
    P {ω | ∃ s ≤ T, c * (s : ℝ) / 2 + β ≤ B s ω} ≤ ENNReal.ofReal (Real.exp (-(c * β))) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Real.exp (c * B t ω - c ^ 2 * (t : ℝ) / 2) := by
    filter_upwards [hBc] with ω hω
    fun_prop
  have hD := doob_maximal_ineq_banach (hB.martingale_exp c) hcont le_rfl T (Real.exp_pos (c * β))
  -- `E[Z_T] = 1`
  have hE : ∫⁻ ω, ‖Real.exp (c * B T ω - c ^ 2 * (T : ℝ) / 2)‖ₑ ^ (1 : ℝ) ∂P = 1 := by
    simp_rw [ENNReal.rpow_one, Real.enorm_eq_ofReal (Real.exp_pos _).le]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_mul_sub_of_hasLaw (hB.hasLaw_eval T) c _)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      integral_exp_mul_sub_of_hasLaw (hB.hasLaw_eval T) c, ENNReal.ofReal_one]
  rw [hE, mul_one, Real.rpow_one, one_div, ← Real.exp_neg] at hD
  refine (measure_mono fun ω hω ↦ ?_).trans hD
  obtain ⟨s, hsT, hs⟩ := hω
  have hle : Real.exp (c * β) ≤ Real.exp (c * B s ω - c ^ 2 * (s : ℝ) / 2) := by
    rw [Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hs hc.le]
  calc ENNReal.ofReal (Real.exp (c * β))
      ≤ ‖Real.exp (c * B s ω - c ^ 2 * (s : ℝ) / 2)‖ₑ := by
        rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal hle
    _ ≤ ⨆ t ∈ Set.Icc 0 T, ‖Real.exp (c * B t ω - c ^ 2 * (t : ℝ) / 2)‖ₑ :=
        le_iSup₂_of_le (f := fun t (_ : t ∈ Set.Icc 0 T) ↦
          ‖Real.exp (c * B t ω - c ^ 2 * (t : ℝ) / 2)‖ₑ) s ⟨zero_le, hsT⟩ le_rfl

end AnalysisBase.Stochastic
