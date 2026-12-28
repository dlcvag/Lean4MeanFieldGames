/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ContinuousItoProcess
import AnalysisBase.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.ItoIsometry
import AnalysisBase.Stochastic.SDEUniqueness

/-! # Uniqueness of geometric Brownian motion

Øksendal, *Stochastic Differential Equations*, Example 5.1.1 with Theorem 5.2.1: every solution of
the population growth equation (5.1.3) `dX_t = r X_t dt + α X_t dB_t`, `0 ≤ t ≤ T`, `X_0 = Z`, in
the sense of Theorem 5.2.1 (`IsSDESolution`, with `n = m = 1`), is the geometric Brownian motion
(5.1.5) `Z exp((r - ½α²) t + α B_t)`, almost surely for all `t ≤ T` at once, when `Z` is
`ℱ_0`-measurable with `E|Z|² < ∞`.

The book derives (5.1.5) from (5.1.3) by Itô's formula for `ln N_t`, which assumes `N_t > 0`. Here
the result is reduced to the statement that (5.1.5) solves (5.1.3), as a continuous Itô process, for
every `ℱ_0`-measurable initial value, which is taken as a hypothesis. Given it:

* the process (5.1.5) started at the coordinate `Z_0` of `Z`, embedded in `ℝ¹`, is a solution in
  the sense of Theorem 5.2.1. Its integrated form (5.2.3) is that of the Itô process, with
  `N_0 = Z_0` almost surely since `B_0 = 0` almost surely, and (5.2.5),
  `E ∫_0^T |N_t|² dt < ∞`, holds because `N_0` is independent of `B_t`, so that
  `E[N_t²] = E[N_0²] e^{2(r - ½α²) t} E[e^{2α B_t}] = E[N_0²] e^{(2r + α²) t}` by the moment
  generating function of the Gaussian law of `B_t`;
* the coefficients `b(t, x) = r x` and `σ(t, x) = α x` have linear growth (5.2.1) and are Lipschitz
  (5.2.2), with constant `|r| + |α|`, so uniqueness (Theorem 5.2.1, `ae_eq_of_isSDESolution`)
  identifies `X` with that solution.

The joint measurability and the continuous paths of `B` are hypotheses of the challenge, which the
proof that (5.1.5) solves (5.1.3) uses. Given that statement, the argument here doesn't need them,
so they are not hypotheses here.

## Main results

* `AnalysisBase.Stochastic.ae_eq_geometricBrownian_of_isSDESolution_of_isContinuousItoProcess`:
  every solution of (5.1.3) on `[0, T]` is (5.1.5), given that (5.1.5) is the continuous Itô
  process `dN_t = r N_t dt + α N_t dB_t` for every `ℱ_0`-measurable `N_0` (Øksendal,
  Example 5.1.1 with Theorem 5.2.1). -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- In `ℝ¹`, the norm of a vector is the absolute value of its coordinate. -/
private lemma norm_eq_abs_apply_zero (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- In `ℝ¹`, the extended norm of a vector is that of its coordinate. -/
private lemma enorm_eq_enorm_apply_zero (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ₑ = ‖x 0‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_eq_abs_apply_zero, Real.norm_eq_abs]

/-- The diffusion coefficient `σ(x) = α x` of `ℝ¹` has Frobenius norm `|α| ‖x‖`. -/
private lemma sqrt_sum_sum_mul_sq (α : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    Real.sqrt (∑ i, ∑ _j : Fin 1, (α * x i) ^ 2) = |α| * ‖x‖ := by
  rw [Fin.sum_univ_one, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, abs_mul, norm_eq_abs_apply_zero]

/-- (5.2.5) for geometric Brownian motion: if `W` is a real Brownian motion for `ℱ` and `N₀` is
`ℱ_0`-measurable with `E[N₀²] < ∞`, then `N_t = N₀ exp(c t + α W_t)` satisfies
`E ∫_0^T N_t² dt < ∞`. Indeed `E[N_t²] = e^{2ct} E[N₀²] E[e^{2α W_t}] = e^{2ct + 2α² t} E[N₀²]`,
by the independence of `N₀` and `W_t` and the Gaussian law of `W_t`. -/
private lemma lintegral_lintegral_enorm_sq_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {W : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal W ℱ P) (c α : ℝ) (T : ℝ≥0) {N₀ : Ω → ℝ}
    (hN₀ : Measurable[ℱ 0] N₀) (hN₀2 : ∫⁻ ω, ‖N₀ ω‖ₑ ^ 2 ∂P < ∞) {N : ℝ≥0 → Ω → ℝ}
    (hNm : Measurable (Function.uncurry N))
    (hN : ∀ t ω, N t ω = N₀ ω * Real.exp (c * t + α * W t ω)) :
    ∫⁻ ω, ∫⁻ t, ‖N t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞ := by
  have hP : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  have hN₀m : Measurable N₀ := hN₀.mono (ℱ.le 0) le_rfl
  have hexpm : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (2 * α * x)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_id.const_mul _))
  -- `E[e^{2α W_t}] = e^{2α² t}`, from the Gaussian law of `W_t`
  have hexp : ∀ t : ℝ≥0, ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * α * W t ω)) ∂P =
      ENNReal.ofReal (Real.exp (2 * α ^ 2 * t)) := by
    intro t
    have hlaw := hW.hasLaw_eval t
    have hint : Integrable (fun ω ↦ Real.exp (2 * α * W t ω)) P :=
      hlaw.integrable_fun_comp (integrable_exp_mul_gaussianReal (2 * α))
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    have h := mgf_gaussianReal hlaw (2 * α)
    rw [mgf] at h
    rw [h]
    congr 2
    ring
  -- `N₀` is independent of `W_t`, since `W_0 = 0` almost surely
  have hind : ∀ t : ℝ≥0, (fun ω ↦ ‖N₀ ω‖ₑ ^ 2) ⟂ᵢ[P]
      fun ω ↦ ENNReal.ofReal (Real.exp (2 * α * W t ω)) := by
    intro t
    have h0 : (fun ω ↦ W t ω - W 0 ω) =ᵐ[P] W t := by
      filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
      rw [hω, sub_zero]
    exact ((hW.indepFun_inc (zero_le : (0 : ℝ≥0) ≤ t) hN₀).congr (ae_eq_refl N₀) h0).comp
      (measurable_enorm.pow_const 2) hexpm
  -- `E[N_t²] = e^{2ct} E[N₀²] e^{2α² t}`
  have hmom : ∀ t : ℝ≥0, ∫⁻ ω, ‖N t ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (Real.exp (2 * c * t)) *
      ((∫⁻ ω, ‖N₀ ω‖ₑ ^ 2 ∂P) * ENNReal.ofReal (Real.exp (2 * α ^ 2 * t))) := by
    intro t
    have hpt : ∀ ω, ‖N t ω‖ₑ ^ 2 = ENNReal.ofReal (Real.exp (2 * c * t)) *
        (‖N₀ ω‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * α * W t ω))) := by
      intro ω
      have h1 : Real.exp (c * t + α * W t ω) ^ 2 =
          Real.exp (2 * c * t) * Real.exp (2 * α * W t ω) := by
        rw [← Real.exp_add, sq, ← Real.exp_add]
        congr 1
        ring
      rw [hN, enorm_mul, Real.enorm_eq_ofReal (Real.exp_pos _).le, mul_pow,
        ← ENNReal.ofReal_pow (Real.exp_pos _).le, h1, ENNReal.ofReal_mul (Real.exp_pos _).le]
      ring
    have hWt : Measurable (W t) := (hW.adapted t).mono (ℱ.le t) le_rfl
    have hgm : AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp (2 * α * W t ω))) P :=
      (hexpm.comp hWt).aemeasurable
    rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
        (hN₀m.enorm.pow_const 2).aemeasurable hgm (hind t), hexp t]
  -- the uniform bound for `t ≤ T`
  set K := ENNReal.ofReal (Real.exp (2 * |c| * T)) *
    ((∫⁻ ω, ‖N₀ ω‖ₑ ^ 2 ∂P) * ENNReal.ofReal (Real.exp (2 * α ^ 2 * T))) with hK
  have hKlt : K < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hN₀2 ENNReal.ofReal_lt_top)
  have hle : ∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∫⁻ ω, ‖N t ω‖ₑ ^ 2 ∂P ≤ K := by
    rintro t ⟨-, htT⟩
    have htT' : (t : ℝ) ≤ T := by exact_mod_cast htT
    have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
    have h1 : 2 * c * t ≤ 2 * |c| * T := by
      nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self c)) ht0,
        mul_nonneg (abs_nonneg c) (sub_nonneg.2 htT')]
    have h2 : 2 * α ^ 2 * t ≤ 2 * α ^ 2 * T :=
      mul_le_mul_of_nonneg_left htT' (by positivity)
    rw [hmom t]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h1))
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h2)))
  -- Tonelli
  have hmeas : AEMeasurable (Function.uncurry fun (ω : Ω) (t : ℝ≥0) ↦ ‖N t ω‖ₑ ^ 2)
      (P.prod (timeVolume 0 T)) :=
    ((hNm.comp measurable_swap).enorm.pow_const 2).aemeasurable
  rw [lintegral_lintegral_swap hmeas]
  calc ∫⁻ t, ∫⁻ ω, ‖N t ω‖ₑ ^ 2 ∂P ∂(timeVolume 0 T)
      ≤ ∫⁻ _, K ∂(timeVolume 0 T) := by
        refine lintegral_mono_ae ?_
        filter_upwards [(ae_restrict_mem measurableSet_Icc :
          ∀ᵐ t ∂(timeVolume 0 T), t ∈ Set.Icc 0 T)] with t ht
        exact hle t ht
    _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top hKlt (measure_lt_top _ _)

/-- **Every solution of the population growth equation is a geometric Brownian motion**
(Øksendal, Example 5.1.1, with Theorem 5.2.1), given that geometric Brownian motion solves it: let
`B` be a one-dimensional Brownian motion for `ℱ`, and let `Z` be `ℱ_0`-measurable with
`E|Z|² < ∞`. Suppose that for every
`ℱ_0`-measurable `N_0`, `N_t = N_0 exp((r - ½α²) t + α B_t)` is the continuous Itô process
`dN_t = r N_t dt + α N_t dB_t` (5.1.3), (5.1.5). If `X` solves `dX_t = r X_t dt + α X_t dB_t`,
`0 ≤ t ≤ T`, `X_0 = Z`, then almost surely `X_t = Z exp((r - ½α²) t + α B_t)` for all `t ≤ T`. -/
theorem ae_eq_geometricBrownian_of_isSDESolution_of_isContinuousItoProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (r α : ℝ) {T : ℝ≥0}
    {Z : Ω → EuclideanSpace ℝ (Fin 1)} (hZ : Measurable[ℱ 0] Z)
    (hZ2 : ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P < ∞) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : IsSDESolution X (fun _ x ↦ r • x) (fun _ x i _ ↦ α * x i) Z B ℱ P T)
    (hgbm : ∀ N₀ : Ω → ℝ, Measurable[ℱ 0] N₀ → ∀ N : ℝ≥0 → Ω → ℝ,
      (∀ t ω, N t ω = N₀ ω * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω 0)) →
      IsContinuousItoProcess N (fun t ω ↦ r * N t ω) (fun t ω ↦ α * N t ω)
        (fun t ω ↦ B t ω 0) ℱ P) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω 0 = Z ω 0 * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω 0) := by
  have hcoord : ∀ i : Fin 1, Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ x i :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  have hB0 := hB.isFilteredPreBrownianReal_coord 0
  -- the geometric Brownian motion (5.1.5) started at the coordinate of `Z`
  have hZ0 : Measurable[ℱ 0] fun ω ↦ Z ω 0 := (hcoord 0).comp hZ
  obtain ⟨N, hNeq⟩ : ∃ N : ℝ≥0 → Ω → ℝ,
      ∀ t ω, N t ω = Z ω 0 * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω 0) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hN := hgbm (fun ω ↦ Z ω 0) hZ0 N hNeq
  have hN0 : ∀ᵐ ω ∂P, N 0 ω = Z ω 0 := by
    filter_upwards [hB0.eval_zero_ae_eq_zero] with ω hω
    have hω' : B 0 ω 0 = 0 := hω
    rw [hNeq, hω']
    simp
  -- its embedding in `ℝ¹`
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1),
      ∀ t ω, Y t ω = WithLp.toLp 2 (fun _ ↦ N t ω) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hYfun : Y = fun t ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ N t ω) :=
    funext fun t ↦ funext fun ω ↦ hYdef t ω
  have hYN : ∀ t ω, Y t ω 0 = N t ω := fun t ω ↦
    congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hYdef t ω)
  have hYnorm : ∀ t ω, ‖Y t ω‖ₑ = ‖N t ω‖ₑ := fun t ω ↦ by
    rw [enorm_eq_enorm_apply_zero, hYN]
  have he : Continuous fun c : ℝ ↦
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ c) : EuclideanSpace ℝ (Fin 1)) := by
    fun_prop
  have hZ02 : ∫⁻ ω, ‖Z ω 0‖ₑ ^ 2 ∂P < ∞ := by
    simpa only [enorm_eq_enorm_apply_zero] using hZ2
  -- it solves the equation in the sense of Theorem 5.2.1
  have hY : IsSDESolution Y (fun _ x ↦ r • x) (fun _ x i _ ↦ α * x i) Z B ℱ P T :=
    { measurable := by
        rw [hYfun]
        exact he.measurable.comp hN.measurable
      adapted := fun t ↦ by
        rw [hYfun]
        exact he.measurable.comp (hN.adapted t)
      ae_continuousOn := by
        filter_upwards [hN.ae_continuous] with ω hω
        rw [hYfun]
        exact (he.comp hω).continuousOn
      lintegral_sq_lt_top := by
        simp only [hYnorm]
        exact lintegral_lintegral_enorm_sq_lt_top hB0 (r - α ^ 2 / 2) α T hZ0 hZ02
          hN.measurable hNeq
      measurable_drift := by
        intro i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simpa only [PiLp.smul_apply, smul_eq_mul, hYN] using hN.measurable_drift
      adapted_drift := by
        intro i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simpa only [PiLp.smul_apply, smul_eq_mul, hYN] using hN.adapted_drift
      ae_lintegral_drift_lt_top := by
        intro i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp only [PiLp.smul_apply, smul_eq_mul, hYN]
        filter_upwards [hN.ae_lintegral_drift_lt_top] with ω hω
        exact hω T
      mem_itoClassW := by
        intro i j
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simpa only [hYN] using hN.mem_itoClassW T
      ae_eq := by
        intro t _ i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp only [Fin.sum_univ_one, PiLp.smul_apply, smul_eq_mul, hYN]
        filter_upwards [hN.ae_eq t, hN0] with ω h1 h2
        linear_combination h1 + h2 }
  -- the coefficients have linear growth and are Lipschitz
  have hb : Measurable (Function.uncurry
      fun (_ : ℝ≥0) (x : EuclideanSpace ℝ (Fin 1)) ↦ r • x) := by
    change Measurable fun p : ℝ≥0 × EuclideanSpace ℝ (Fin 1) ↦ r • p.2
    fun_prop
  have hσ : Measurable (Function.uncurry
      fun (_ : ℝ≥0) (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) (_ : Fin 1) ↦ α * x i) := by
    change Measurable fun (p : ℝ≥0 × EuclideanSpace ℝ (Fin 1)) (i : Fin 1) (_ : Fin 1) ↦
      α * p.2 i
    exact Measurable.of_eval fun i ↦ Measurable.of_eval fun _ ↦
      measurable_const.mul ((hcoord i).comp measurable_snd)
  have hC : ∀ t ≤ T, ∀ x : EuclideanSpace ℝ (Fin 1),
      ‖r • x‖ + Real.sqrt (∑ i, ∑ _j : Fin 1, (α * x i) ^ 2) ≤ (|r| + |α|) * (1 + ‖x‖) := by
    intro t _ x
    rw [sqrt_sum_sum_mul_sq, norm_smul, Real.norm_eq_abs]
    nlinarith [abs_nonneg r, abs_nonneg α, norm_nonneg x]
  have hD : ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ (Fin 1),
      ‖r • x - r • y‖ + Real.sqrt (∑ i, ∑ _j : Fin 1, (α * x i - α * y i) ^ 2) ≤
        (|r| + |α|) * ‖x - y‖ := by
    intro t _ x y
    have h : ∀ i, α * x i - α * y i = α * (x - y) i := fun i ↦ by
      rw [PiLp.sub_apply, mul_sub]
    simp only [h]
    rw [sqrt_sum_sum_mul_sq, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact (add_mul _ _ _).ge
  -- uniqueness (Theorem 5.2.1)
  have huniq := ae_eq_of_isSDESolution (b := fun _ x ↦ r • x) (σ := fun _ x i _ ↦ α * x i)
    hB hb hσ hC hD hX hY
  filter_upwards [huniq] with ω hω t ht
  rw [hω t ht, hYN, hNeq]

end AnalysisBase.Stochastic
