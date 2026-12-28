/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# An `L²` limit of normal random vectors is normal (Øksendal, Theorem A.7)

Øksendal, *Stochastic Differential Equations*, Theorem A.7: if `X_k` is normal for every `k`, and
`X_k → X` in `L²(P)`, then `X` is normal. "Normal" is meant in the book's extended sense of
Appendix A, where the covariance matrix may be singular. This is Mathlib's `HasGaussianLaw`: every
continuous linear functional of `X` is a real Gaussian, possibly with variance `0`.

The proof is the book's, by characteristic functions. For real random variables, `L²` convergence
gives the convergence of the means and of the variances, and the bound
`|e^{iuy} - e^{iuy'}| ≤ |u| |y - y'|` gives the convergence of the characteristic functions of the
laws. The characteristic functions `exp(i u m_k - v_k u² / 2)` of the Gaussian laws of the `X_k`
converge to that of the Gaussian law with the limit mean and variance, which is therefore the law
of `X`. A random variable in a normed space reduces to the real case through its continuous linear
functionals.

## Main results

* `AnalysisBase.Stochastic.hasGaussianLaw_of_tendsto_lintegral_sq_real`: an `L²` limit, along any
  nontrivial filter, of real Gaussian random variables is Gaussian.
* `AnalysisBase.Stochastic.hasGaussianLaw_of_tendsto_lintegral_sq'`: the same for random
  variables in a real normed space.
* `AnalysisBase.Stochastic.hasGaussianLaw_of_tendsto_lintegral_sq`: Theorem A.7, for sequences of
  random vectors in `ℝⁿ`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace AnalysisBase.Stochastic

open Complex in
/-- `|e^{iua} - e^{iub}| ≤ |u| |a - b|` for real `u`, `a`, `b`. -/
private lemma norm_cexp_mul_I_sub_cexp_mul_I_le (u a b : ℝ) :
    ‖cexp (u * a * I) - cexp (u * b * I)‖ ≤ |u| * |a - b| := by
  have h : cexp (u * a * I) - cexp (u * b * I) =
      cexp (↑(u * b) * I) * (cexp (I * ↑(u * (a - b))) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2 <;> push_cast <;> ring
  rw [h, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  calc _ ≤ ‖u * (a - b)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |u| * |a - b| := by rw [Real.norm_eq_abs, abs_mul]

/-- The hypothesis `∫⁻ ‖f_k‖ₑ² → 0` of the theorems below, as `‖f_k‖_{L²} → 0`. -/
private lemma tendsto_eLpNorm_two_of_tendsto_lintegral_sq {Ω E ι : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] {P : Measure Ω} {l : Filter ι}
    {f : ι → Ω → E} (hf : ∀ k, AEStronglyMeasurable (f k) P)
    (h : Tendsto (fun k ↦ ∫⁻ ω, ‖f k ω‖ₑ ^ 2 ∂P) l (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm (f k) 2 P) l (𝓝 0) := by
  have heq : ∀ k, eLpNorm (f k) 2 P = (∫⁻ ω, ‖f k ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
    intro k
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hf k)]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hc : Tendsto (fun x : ℝ≥0∞ ↦ x ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  exact (hc.comp h).congr fun k ↦ (heq k).symm

open Complex in
/-- **An `L²` limit of real Gaussian random variables is Gaussian**: if `Y_k` is a real Gaussian
random variable for every `k`, and `Y_k → Y` in `L²(P)` along a nontrivial filter, that is, `Y` is
a random variable with `E[|Y_k - Y|²] → 0`, then `Y` is Gaussian. -/
theorem hasGaussianLaw_of_tendsto_lintegral_sq_real {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Filter ι} [l.NeBot] {Y : ι → Ω → ℝ}
    {Ylim : Ω → ℝ} (hY : ∀ k, HasGaussianLaw (Y k) P) (hYlim : AEMeasurable Ylim P)
    (hlim : Tendsto (fun k ↦ ∫⁻ ω, ‖Y k ω - Ylim ω‖ₑ ^ 2 ∂P) l (𝓝 0)) :
    HasGaussianLaw Ylim P := by
  have hm : ∀ k, AEStronglyMeasurable (Y k - Ylim) P := fun k ↦
    ((hY k).aemeasurable.sub hYlim).aestronglyMeasurable
  -- `‖Y_k - Y‖_{L²} → 0`, hence `‖Y_k - Y‖_{L¹} → 0`
  have h2 : Tendsto (fun k ↦ eLpNorm (Y k - Ylim) 2 P) l (𝓝 0) :=
    tendsto_eLpNorm_two_of_tendsto_lintegral_sq hm hlim
  have h1 : Tendsto (fun k ↦ eLpNorm (Y k - Ylim) 1 P) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
      fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  -- `Y ∈ L²`
  have hYlim2 : MemLp Ylim 2 P := by
    obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    simpa using (hY k).memLp_two.sub (memLp_iff.2 hk)
  -- the means converge
  have hmean : Tendsto (fun k ↦ P[Y k]) l (𝓝 P[Ylim]) :=
    tendsto_integral_of_L1' Ylim (.of_forall fun k ↦ (hY k).integrable) h1
  -- the second moments converge: `Y_k² - Y² = (Y_k - Y) (Y_k - Y + 2 Y)` and Hölder
  have hsq : Tendsto (fun k ↦ P[Y k ^ 2]) l (𝓝 P[Ylim ^ 2]) := by
    have hC : eLpNorm Ylim 2 P ≠ ⊤ := hYlim2.eLpNorm_ne_top
    have hb : ∀ k, eLpNorm (Y k ^ 2 - Ylim ^ 2) 1 P ≤
        eLpNorm (Y k - Ylim) 2 P * (eLpNorm (Y k - Ylim) 2 P + 2 * eLpNorm Ylim 2 P) := by
      intro k
      have heq : Y k ^ 2 - Ylim ^ 2 = (Y k - Ylim) • (Y k - Ylim + (2 : ℝ) • Ylim) := by
        funext ω
        change Y k ω ^ 2 - Ylim ω ^ 2 = (Y k ω - Ylim ω) * (Y k ω - Ylim ω + 2 * Ylim ω)
        ring
      rw [heq]
      refine (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (hm k)
        ((hm k).add (hYlim.aestronglyMeasurable.const_smul 2))).trans ?_
      gcongr
      refine (eLpNorm_add_le one_le_two).trans_eq ?_
      rw [eLpNorm_const_smul, show ‖(2 : ℝ)‖ₑ = 2 by simpa using Real.enorm_natCast 2]
    have ht : Tendsto (fun k ↦ eLpNorm (Y k - Ylim) 2 P *
        (eLpNorm (Y k - Ylim) 2 P + 2 * eLpNorm Ylim 2 P)) l (𝓝 0) := by
      have hc : (0 : ℝ≥0∞) + 2 * eLpNorm Ylim 2 P ≠ ⊤ := by
        rw [zero_add]
        exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC
      simpa using ENNReal.Tendsto.mul h2 (Or.inr hc) (h2.add tendsto_const_nhds)
        (Or.inr ENNReal.zero_ne_top)
    exact tendsto_integral_of_L1' (Ylim ^ 2) (.of_forall fun k ↦ (hY k).memLp_two.integrable_sq)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le) hb)
  -- the variances converge
  have hvar : Tendsto (fun k ↦ Var[Y k; P]) l (𝓝 Var[Ylim; P]) := by
    rw [variance_eq_sub hYlim2]
    exact (hsq.sub (hmean.pow 2)).congr fun k ↦ (variance_eq_sub (hY k).memLp_two).symm
  -- the characteristic functions of the laws converge
  have hchar : ∀ u : ℝ, Tendsto (fun k ↦ charFun (P.map (Y k)) u) l
      (𝓝 (charFun (P.map Ylim) u)) := by
    intro u
    have hmap : ∀ Z : Ω → ℝ, AEMeasurable Z P →
        charFun (P.map Z) u = ∫ ω, cexp (u * Z ω * I) ∂P := by
      intro Z hZ
      rw [charFun_apply_real, integral_map hZ (by fun_prop)]
    have hcm : ∀ Z : Ω → ℝ, AEMeasurable Z P →
        AEStronglyMeasurable (fun ω ↦ cexp (u * Z ω * I)) P := fun Z hZ ↦
      ((by fun_prop : Continuous fun x : ℝ ↦ cexp (u * x * I)).measurable.comp_aemeasurable
        hZ).aestronglyMeasurable
    have hb : ∀ k, eLpNorm ((fun ω ↦ cexp (u * Y k ω * I)) - fun ω ↦ cexp (u * Ylim ω * I)) 1 P
        ≤ ENNReal.ofReal |u| * eLpNorm (Y k - Ylim) 1 P := fun k ↦
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hcm _ (hY k).aemeasurable).sub (hcm _ hYlim))
        (.of_forall fun ω ↦ norm_cexp_mul_I_sub_cexp_mul_I_le u _ _) 1
    have ht := ENNReal.Tendsto.const_mul h1 (a := ENNReal.ofReal |u|)
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at ht
    rw [hmap Ylim hYlim]
    refine (tendsto_integral_of_L1' _ (.of_forall fun k ↦ ?_)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le) hb)).congr
      fun k ↦ (hmap _ (hY k).aemeasurable).symm
    refine Integrable.of_bound (hcm _ (hY k).aemeasurable) 1 (.of_forall fun ω ↦ ?_)
    rw [← ofReal_mul]
    exact (norm_exp_ofReal_mul_I _).le
  -- the characteristic functions of the Gaussian laws converge
  have hgauss : ∀ u : ℝ, Tendsto (fun k ↦ charFun (P.map (Y k)) u) l
      (𝓝 (charFun (gaussianReal P[Ylim] Var[Ylim; P].toNNReal) u)) := by
    intro u
    have hg : Continuous fun p : ℝ × ℝ ↦ charFun (gaussianReal p.1 p.2.toNNReal) u := by
      simp only [charFun_gaussianReal, Real.coe_toNNReal']
      fun_prop
    exact ((hg.tendsto _).comp (hmean.prodMk_nhds hvar)).congr fun k ↦ by
      simp [(hY k).map_eq_gaussianReal]
  have hlaw : P.map Ylim = gaussianReal P[Ylim] Var[Ylim; P].toNNReal :=
    Measure.ext_of_charFun (funext fun u ↦ tendsto_nhds_unique (hchar u) (hgauss u))
  exact ⟨hYlim, by rw [hlaw]; infer_instance⟩

/-- **An `L²` limit of Gaussian random variables is Gaussian**: if `X_k` is a Gaussian random
variable in a real normed space `E` for every `k`, and `X_k → X` in `L²(P)` along a nontrivial
filter, that is, `X` is a random variable with `E[‖X_k - X‖²] → 0`, then `X` is Gaussian. The
space `E` need not be complete, separable or finite-dimensional. -/
theorem hasGaussianLaw_of_tendsto_lintegral_sq' {Ω E ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {l : Filter ι} [l.NeBot] {X : ι → Ω → E}
    {Xlim : Ω → E} (hX : ∀ k, HasGaussianLaw (X k) P) (hXlim : AEMeasurable Xlim P)
    (hlim : Tendsto (fun k ↦ ∫⁻ ω, ‖X k ω - Xlim ω‖ₑ ^ 2 ∂P) l (𝓝 0)) :
    HasGaussianLaw Xlim P := by
  refine ⟨hXlim, isGaussian_of_isGaussian_map fun L ↦ ?_⟩
  have hL : Measurable L := L.continuous.measurable
  rw [AEMeasurable.map_map_of_aemeasurable hL.aemeasurable hXlim]
  refine (hasGaussianLaw_of_tendsto_lintegral_sq_real (l := l) (Y := fun k ↦ L ∘ X k)
    (fun k ↦ (hX k).map_of_measurable L hL) (hL.comp_aemeasurable hXlim) ?_).isGaussian_map
  -- `‖L (X_k) - L (X)‖ ≤ ‖L‖ ‖X_k - X‖`
  have hb : ∀ k, ∫⁻ ω, ‖(L ∘ X k) ω - (L ∘ Xlim) ω‖ₑ ^ 2 ∂P ≤
      ‖L‖ₑ ^ 2 * ∫⁻ ω, ‖X k ω - Xlim ω‖ₑ ^ 2 ∂P := by
    intro k
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)]
    refine lintegral_mono fun ω ↦ ?_
    rw [Function.comp_apply, Function.comp_apply, ← map_sub, ← mul_pow]
    gcongr
    exact L.le_opENorm _
  have ht := ENNReal.Tendsto.const_mul hlim (a := ‖L‖ₑ ^ 2)
    (Or.inr (ENNReal.pow_ne_top enorm_ne_top))
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le) hb

/-- **An `L²` limit of normal random vectors is normal** (Øksendal, Theorem A.7): if
`X_k : Ω → ℝⁿ` is normal for all `k`, and `X_k → X` in `L²(Ω)`, that is, `X` is a random
variable with `E[|X_k - X|²] → 0` as `k → ∞`, then `X` is normal. -/
theorem hasGaussianLaw_of_tendsto_lintegral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {Xlim : Ω → EuclideanSpace ℝ (Fin n)} (hX : ∀ k, HasGaussianLaw (X k) P)
    (hXlim : AEMeasurable Xlim P)
    (hlim : Tendsto (fun k ↦ ∫⁻ ω, ‖X k ω - Xlim ω‖ₑ ^ 2 ∂P) atTop (𝓝 0)) :
    HasGaussianLaw Xlim P :=
  hasGaussianLaw_of_tendsto_lintegral_sq' hX hXlim hlim

end AnalysisBase.Stochastic
