/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.CharacteristicOperator
import AnalysisBase.Spec.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.CharacteristicOperator
import AnalysisBase.Stochastic.ContinuousItoProcess
import AnalysisBase.Stochastic.ContinuousItoProcessBrownian

/-! # The characteristic operator of Brownian motion on a circle

Øksendal, *Stochastic Differential Equations*, Example 7.5.5: the process `Y = (cos B, sin B)` of
Example 5.1.4, and its rotations, as an Itô diffusion in `ℝ²`, and its characteristic operator.

**Proof.** For a real Brownian motion `β`, the process `p cos β + q sin β` is a continuous Itô
process with drift `-½` times itself and diffusion `-p sin β + q cos β`: this is Itô's formula
(`isContinuousItoProcess_comp`) for `g(t, x) = p cos x + q sin x`, whose second derivative is `-g`.
Taking `(p, q) = (y_1, -y_2)` and `(p, q) = (y_2, y_1)` (in `y = (y_1, y_2)`) gives the two
coordinates of the rotated process, with the equation `Y_i(t) = Y_i(0) + ∫ b_i + ∫ σ_i dB` almost
surely, where `Y(0) = y` almost surely since `B_0 = 0` almost surely. The process is
bounded, since `|Y_t|² = |y|²`, which gives the integrability condition, and the coefficients are
Lipschitz with constant `3 / 2`: the drift contributes `½ |y - z|` and the diffusion `|y - z|`.
The characteristic operator follows from Theorem 7.5.4
(`hasCharacteristicOperatorAt_of_isItoDiffusion`): the value `diffusionOperator b σ f y` is
rewritten by the symmetry of the second derivative of a `C²` function.

## Main results

* `AnalysisBase.Stochastic.isItoDiffusion_brownian_circle`: the rotated Brownian motion is the
  Itô diffusion with `b(z) = -½ z` and `σ(z) = (-z_2, z_1)ᵀ`, started at `y`.
* `AnalysisBase.Stochastic.hasCharacteristicOperatorAt_brownian_circle`: its characteristic
  operator on a `C²` function is
  `½ (y_2² ∂_11 f - 2 y_1 y_2 ∂_12 f + y_1² ∂_22 f - y_1 ∂_1 f - y_2 ∂_2 f)(y)`. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- The function `x ↦ p cos x + q sin x` has derivative `x ↦ -p sin x + q cos x`. -/
private lemma deriv_cos_sin (p q : ℝ) :
    deriv (fun x ↦ p * Real.cos x + q * Real.sin x) = fun x ↦ -p * Real.sin x + q * Real.cos x := by
  funext x
  rw [(((Real.hasDerivAt_cos x).const_mul p).fun_add ((Real.hasDerivAt_sin x).const_mul q)).deriv]
  ring

/-- The function `x ↦ -p sin x + q cos x` has derivative `x ↦ -(p cos x + q sin x)`. -/
private lemma deriv_deriv_cos_sin (p q : ℝ) :
    deriv (deriv fun x ↦ p * Real.cos x + q * Real.sin x) =
      fun x ↦ -(p * Real.cos x + q * Real.sin x) := by
  rw [deriv_cos_sin]
  funext x
  rw [((((Real.hasDerivAt_sin x).const_mul (-p)).fun_add
    ((Real.hasDerivAt_cos x).const_mul q))).deriv]
  ring

/-- **A rotation coordinate is an Itô process**: for a real Brownian motion `β`, the process
`p cos β + q sin β` is the continuous Itô process with drift `-½` times itself and diffusion
`-p sin β + q cos β`, by Itô's formula. -/
private lemma isContinuousItoProcess_cos_sin {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {β : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hβ : IsFilteredPreBrownianReal β ℱ P) (hβm : Measurable (Function.uncurry β))
    (hβc : ∀ᵐ ω ∂P, Continuous fun t ↦ β t ω) (p q : ℝ) :
    IsContinuousItoProcess (fun t ω ↦ p * Real.cos (β t ω) + q * Real.sin (β t ω))
      (fun t ω ↦ -(1 / 2) * (p * Real.cos (β t ω) + q * Real.sin (β t ω)))
      (fun t ω ↦ -p * Real.sin (β t ω) + q * Real.cos (β t ω)) β ℱ P := by
  have hX := isContinuousItoProcess_brownian hβ hβm hβc
  have hg : ContDiffOn ℝ 2
      (Function.uncurry fun (_ : ℝ) (x : ℝ) ↦ p * Real.cos x + q * Real.sin x)
      (Set.Ici 0 ×ˢ Set.univ) :=
    ((contDiff_const.mul (Real.contDiff_cos.comp contDiff_snd)).add
      (contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd))).contDiffOn
  have h := isContinuousItoProcess_comp hβ hβm hβc hX hg
  have hu : (fun (t : ℝ≥0) ω ↦
      derivWithin (fun _ ↦ p * Real.cos (β t ω) + q * Real.sin (β t ω)) (Set.Ici 0) (t : ℝ) +
        deriv (fun x ↦ p * Real.cos x + q * Real.sin x) (β t ω) * 0 +
        deriv (deriv fun x ↦ p * Real.cos x + q * Real.sin x) (β t ω) * 1 ^ 2 / 2) =
      fun t ω ↦ -(1 / 2) * (p * Real.cos (β t ω) + q * Real.sin (β t ω)) := by
    funext t ω
    rw [derivWithin_fun_const, Pi.zero_apply, deriv_deriv_cos_sin]
    ring
  have hv : (fun (t : ℝ≥0) ω ↦ deriv (fun x ↦ p * Real.cos x + q * Real.sin x) (β t ω) * 1) =
      fun t ω ↦ -p * Real.sin (β t ω) + q * Real.cos (β t ω) := by
    funext t ω
    rw [deriv_cos_sin, mul_one]
  exact hu ▸ hv ▸ h

/-- For a `C²` function, the derivative of `y ↦ f'(y) e` in the direction `e'` is `f''(x) e' e`. -/
private lemma fderiv_fderiv_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x e e' : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y e) x e' = fderiv ℝ (fderiv ℝ f) x e' e := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  rw [fderiv_clm_apply hd (differentiableAt_const e)]
  simp

/-- A pair of measurable real functions is a measurable function into `ℝ²`. -/
private lemma measurable_pair {α : Type*} {m : MeasurableSpace α} {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a ↦ !₂[f a, g a] := by
  refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp ?_
  refine measurable_pi_iff.2 fun i ↦ ?_
  fin_cases i
  · exact hf
  · exact hg

/-- The coefficients of the rotation diffusion satisfy the Lipschitz condition (7.1.5) with the
constant `3 / 2`. -/
private lemma lipschitz_circle (y z : EuclideanSpace ℝ (Fin 2)) :
    ‖(-(1 / 2) : ℝ) • y - (-(1 / 2) : ℝ) • z‖ +
      Real.sqrt (∑ i, ∑ _j : Fin 1, (![-y 1, y 0] i - ![-z 1, z 0] i) ^ 2) ≤ 3 / 2 * ‖y - z‖ := by
  have h1 : ‖(-(1 / 2) : ℝ) • y - (-(1 / 2) : ℝ) • z‖ = 1 / 2 * ‖y - z‖ := by
    rw [← smul_sub, norm_smul]
    norm_num
  have h2 : Real.sqrt (∑ i, ∑ _j : Fin 1, (![-y 1, y 0] i - ![-z 1, z 0] i) ^ 2) = ‖y - z‖ := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_two]
    ring
  rw [h1, h2]
  linarith [norm_nonneg (y - z)]

/-- **Brownian motion on a circle is an Itô diffusion** (Øksendal, Examples 5.1.4 and 7.5.5): let
`B` be a one-dimensional Brownian motion and let `y ∈ ℝ²`. The process `Y_t` that is `y` rotated by
the angle `B_t` is the Itô diffusion in `ℝ²` with `b(y) = -½ y` and `σ(y) = (-y_2, y_1)ᵀ`, started
at `y`. For `y = (1, 0)` it is the process `(cos B_t, sin B_t)` on the unit circle. -/
theorem isItoDiffusion_brownian_circle {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (y : EuclideanSpace ℝ (Fin 2)) :
    IsItoDiffusion
      (fun t ω ↦ !₂[y 0 * Real.cos (B t ω 0) - y 1 * Real.sin (B t ω 0),
        y 0 * Real.sin (B t ω 0) + y 1 * Real.cos (B t ω 0)])
      (fun z ↦ (-(1 / 2) : ℝ) • z) (fun z i _ ↦ ![-z 1, z 0] i) 0 y B ℱ P := by
  have hP : IsProbabilityMeasure P := hB.iIndepFun_coord.isProbabilityMeasure
  have hβ := hB.isFilteredPreBrownianReal_coord 0
  have hβm : Measurable (Function.uncurry fun t ω ↦ B t ω 0) :=
    (measurable_pi_apply 0).comp ((WithLp.measurable_ofLp 2 _).comp hBm)
  have hβc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω 0 :=
    hBc.mono fun ω hω ↦ (PiLp.continuous_apply 2 _ 0).comp hω
  have h1 : IsContinuousItoProcess
      (fun t ω ↦ y 0 * Real.cos (B t ω 0) - y 1 * Real.sin (B t ω 0))
      (fun t ω ↦ -(1 / 2) * (y 0 * Real.cos (B t ω 0) - y 1 * Real.sin (B t ω 0)))
      (fun t ω ↦ -(y 0 * Real.sin (B t ω 0) + y 1 * Real.cos (B t ω 0)))
      (fun t ω ↦ B t ω 0) ℱ P := by
    convert isContinuousItoProcess_cos_sin hβ hβm hβc (y 0) (-y 1) using 1 <;>
      (funext t ω; ring)
  have h2 : IsContinuousItoProcess
      (fun t ω ↦ y 0 * Real.sin (B t ω 0) + y 1 * Real.cos (B t ω 0))
      (fun t ω ↦ -(1 / 2) * (y 0 * Real.sin (B t ω 0) + y 1 * Real.cos (B t ω 0)))
      (fun t ω ↦ y 0 * Real.cos (B t ω 0) - y 1 * Real.sin (B t ω 0)) (fun t ω ↦ B t ω 0) ℱ P := by
    convert isContinuousItoProcess_cos_sin hβ hβm hβc (y 1) (y 0) using 1 <;>
      (funext t ω; ring)
  have hmX : Measurable (Function.uncurry fun (t : ℝ≥0) ω ↦
      (!₂[y 0 * Real.cos (B t ω 0) - y 1 * Real.sin (B t ω 0),
        y 0 * Real.sin (B t ω 0) + y 1 * Real.cos (B t ω 0)] : EuclideanSpace ℝ (Fin 2))) :=
    measurable_pair h1.measurable h2.measurable
  have heq : ∀ t : ℝ≥0, ∀ i, (fun ω ↦ (!₂[y 0 * Real.cos (B t ω 0) - y 1 * Real.sin (B t ω 0),
        y 0 * Real.sin (B t ω 0) + y 1 * Real.cos (B t ω 0)] : EuclideanSpace ℝ (Fin 2)) i) =ᵐ[P]
      fun ω ↦ y i + ∫ r, ((-(1 / 2) : ℝ) • (!₂[y 0 * Real.cos (B r ω 0) - y 1 * Real.sin (B r ω 0),
        y 0 * Real.sin (B r ω 0) + y 1 * Real.cos (B r ω 0)] : EuclideanSpace ℝ (Fin 2))) i
          ∂(timeVolume 0 t) +
        ∑ j, itoIntegralW (fun r ω ↦ B r ω j) ℱ P 0 t (fun r ω ↦ ![-(!₂[
          y 0 * Real.cos (B r ω 0) - y 1 * Real.sin (B r ω 0),
          y 0 * Real.sin (B r ω 0) + y 1 * Real.cos (B r ω 0)] : EuclideanSpace ℝ (Fin 2)) 1,
          (!₂[y 0 * Real.cos (B r ω 0) - y 1 * Real.sin (B r ω 0),
          y 0 * Real.sin (B r ω 0) + y 1 * Real.cos (B r ω 0)] : EuclideanSpace ℝ (Fin 2)) 0] i) ω
      := by
    intro t i
    fin_cases i
    · filter_upwards [h1.ae_eq t, hβ.eval_zero_ae_eq_zero] with ω h h0
      simpa [h0] using h
    · filter_upwards [h2.ae_eq t, hβ.eval_zero_ae_eq_zero] with ω h h0
      simpa [h0] using h
  refine ⟨⟨3 / 2, lipschitz_circle⟩, hB, hBm, hBc, hmX,
    fun t ↦ measurable_pair (h1.adapted t) (h2.adapted t), ?_, ?_, fun t _ i ↦ heq t i⟩
  · filter_upwards [h1.ae_continuous, h2.ae_continuous] with ω a b
    refine Continuous.continuousOn ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact a
    · exact b
  · intro T
    have hnorm : ∀ (t : ℝ≥0) ω, ‖(!₂[y 0 * Real.cos (B t ω 0) - y 1 * Real.sin (B t ω 0),
        y 0 * Real.sin (B t ω 0) + y 1 * Real.cos (B t ω 0)] : EuclideanSpace ℝ (Fin 2))‖ₑ ^ 2 =
        ENNReal.ofReal (y 0 ^ 2 + y 1 ^ 2) := by
      intro t ω
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq]
      congr 1
      simp only [Fin.sum_univ_two, Fin.isValue]
      have := Real.sin_sq_add_cos_sq (B t ω 0)
      simp
      linear_combination (y 0 ^ 2 + y 1 ^ 2) * this
    simp only [hnorm, lintegral_const, measure_univ, mul_one, timeVolume_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **The characteristic operator of Brownian motion on a circle** (Øksendal, Example 7.5.5): let
`Y` be the Itô diffusion `dY_1 = -½ Y_1 dt - Y_2 dB`, `dY_2 = -½ Y_2 dt + Y_1 dB` in `ℝ²` started at
`y`, and let `f` be a `C²` function. Then the characteristic operator of `Y` is defined for `f` at
`y`, and
`𝒜 f(y) = ½ (y_2² ∂_11 f - 2 y_1 y_2 ∂_12 f + y_1² ∂_22 f - y_1 ∂_1 f - y_2 ∂_2 f)(y)`. -/
theorem hasCharacteristicOperatorAt_brownian_circle {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {y : EuclideanSpace ℝ (Fin 2)} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    (hY : IsItoDiffusion Y (fun z ↦ (-(1 / 2) : ℝ) • z) (fun z i _ ↦ ![-z 1, z 0] i) 0 y B ℱ P)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f) :
    HasCharacteristicOperatorAt Y P f y
      ((y 1 ^ 2 * fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single 0 1)) y
            (EuclideanSpace.single 0 1) -
          2 * y 0 * y 1 * fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single 1 1)) y
            (EuclideanSpace.single 0 1) +
          y 0 ^ 2 * fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single 1 1)) y
            (EuclideanSpace.single 1 1) -
          y 0 * fderiv ℝ f y (EuclideanSpace.single 0 1) -
          y 1 * fderiv ℝ f y (EuclideanSpace.single 1 1)) / 2) := by
  have h := hasCharacteristicOperatorAt_of_isItoDiffusion hY hf
  have hsym : fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single 0 1)) y
      (EuclideanSpace.single 1 1) =
      fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single 1 1)) y
        (EuclideanSpace.single 0 1) := by
    rw [fderiv_fderiv_apply_eq hf, fderiv_fderiv_apply_eq hf]
    exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  convert h using 1
  unfold diffusionOperator
  simp only [Fin.sum_univ_two, Fin.isValue, one_div, neg_smul, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul, neg_mul, Finset.sum_neg_distrib, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_const, Finset.card_singleton, one_smul, Matrix.cons_val_zero, mul_neg,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_neg, neg_add_rev, Nat.succ_eq_add_one,
    Nat.reduceAdd]
  rw [hsym]
  ring

end AnalysisBase.Stochastic
