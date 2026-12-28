/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.TorusPoincare
import MFG.Weak.PowerGrowthVariational

/-!
# Uniform a priori bound for power-growth variational solutions

The energy identity and Hamilton–Jacobi inequality control the density and the
mean of the value function. Poincaré–Wirtinger then closes the gradient estimate.
All cube integrals use the probability measure of the fundamental cell.

* `MFG.Weak.PowerGrowth.uniform_estimates`: the constant `C₀` depends only on the dimension `d`, on
  the growth constants `C`, `α`, `β`, and on a bound `R` for `‖V‖`, and it is quantified before the
  Hamiltonian: one `C₀` serves every `H`, `DpH` with the hypotheses, every `ε ≥ 0` and every
  solution `w ∈ K` of `0 ≤ (A + ε J)(w)(v - w)` for all `v ∈ K`.
* `MFG.Weak.PowerGrowth.uniform_estimates_of_regularizer`: the same bound for the operator
  `A + ε J` with any regularizer `J` such that, at the solution `w`, `J w (η, 0) = 0` for every
  density `η` and `0 ≤ J w w`. The value regularizer and the coordinatewise value regularizer are
  two instances (`uniform_estimates` and `uniform_estimates_coordinate`).
* `MFG.Weak.PowerGrowth.exists_uniform_vi_bound`: the same bound for fixed data.
-/

open MeasureTheory Filter Set
open MFG.Systems.PowerGrowth AnalysisBase.Domains
open AnalysisBase.Sobolev
open scoped ENNReal

namespace MFG.Weak.PowerGrowth

noncomputable section

private instance cubeMeasure_probability_apriori (d : ℕ) :
    IsProbabilityMeasure (cubeMeasure d) := ⟨cubeMeasure_univ d⟩

/-- A strictly lower positive power cannot prevent a uniform bound. -/
theorem exists_bound_of_rpow_le {a b c : ℝ} (hb : 0 < b) (hab : b < a)
    (hc : 0 ≤ c) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 ≤ t → t ^ a ≤ c * (t ^ b + 1) → t ≤ M := by
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop (2 * c + 1))
  refine ⟨max R 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro t ht hineq
  by_contra h
  have hlarge : max R 1 ≤ t := (lt_of_not_ge h).le
  have ht1 : 1 ≤ t := (le_max_right R 1).trans hlarge
  have htpos : 0 < t := zero_lt_one.trans_le ht1
  have htb : 1 ≤ t ^ b := Real.one_le_rpow ht1 hb.le
  have hthreshold := hR t ((le_max_left R 1).trans hlarge)
  have hmul := mul_le_mul_of_nonneg_right hthreshold (Real.rpow_nonneg ht b)
  have heq : t ^ (a - b) * t ^ b = t ^ a := by
    rw [← Real.rpow_add htpos]
    congr 1
    ring
  rw [heq] at hmul
  nlinarith

private lemma lpNorm_mono_exponent_cube {d : ℕ} {f : Field d} {p q : ℝ≥0∞}
    (hf : MemLp f q (cubeMeasure d)) (hpq : p ≤ q) :
    lpNorm f p (cubeMeasure d) ≤ lpNorm f q (cubeMeasure d) :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hpq)

private lemma integral_abs_le_lpNorm {d : ℕ} {f : Field d} {p : ℝ≥0∞}
    (hf : MemLp f p (cubeMeasure d)) (hp : 1 ≤ p) :
    (∫ x, |f x| ∂cubeMeasure d) ≤ lpNorm f p (cubeMeasure d) := by
  simpa only [lpNorm_one_eq_integral_norm hf.aestronglyMeasurable, Real.norm_eq_abs]
    using lpNorm_mono_exponent_cube hf hp

private lemma integral_mul_bound {d : ℕ} {f g : Field d} {p q : ℝ}
    (hpq : Real.HolderConjugate p q)
    (hf : MemLp f (ENNReal.ofReal p) (cubeMeasure d))
    (hg : MemLp g (ENNReal.ofReal q) (cubeMeasure d)) :
    |∫ x, f x * g x ∂cubeMeasure d| ≤
      lpNorm f (ENNReal.ofReal p) (cubeMeasure d) *
        lpNorm g (ENNReal.ofReal q) (cubeMeasure d) := by
  have h := integral_mul_norm_le_Lp_mul_Lq hpq hf hg
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hpq.pos).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
      ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hpq.pos.le, ENNReal.toReal_ofReal hpq.symm.pos.le]
  calc
    _ ≤ ∫ x, ‖f x * g x‖ ∂cubeMeasure d := norm_integral_le_integral_norm _
    _ ≤ _ := by simpa only [norm_mul, one_div] using h

private lemma lpNorm_norm_rpow_cube {d : ℕ} {f : Field d} {a : ℝ}
    (hf : AEStronglyMeasurable f (cubeMeasure d)) (ha : 0 < a) (p : ℝ≥0∞) :
    lpNorm (fun x => ‖f x‖ ^ a) p (cubeMeasure d) =
      lpNorm f (p * ENNReal.ofReal a) (cubeMeasure d) ^ a := by
  simp only [lpNorm, eLpNorm_norm_rpow _ hf ha, ENNReal.toReal_rpow]

/-- The two scalar mean inequalities bound both density and absolute mean. -/
theorem exists_density_mean_bound {β C R : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hR : 0 ≤ R) :
    ∃ D : ℝ, 0 < D ∧ ∀ t U : ℝ, 0 ≤ t →
      t ^ (β + 1) / C - (C + R) * t ≤ U →
      U ≤ R + C * (t ^ β + 1) → t ≤ D ∧ |U| ≤ D := by
  have hb : 0 < max β 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hba : max β 1 < β + 1 := max_lt (by linarith) (by linarith)
  have hc : 0 ≤ C * (2 * C + R) := by positivity
  obtain ⟨M, hMpos, hM⟩ := exists_bound_of_rpow_le hb hba hc
  let T := max M 1
  have hT : 0 < T := zero_lt_one.trans_le (le_max_right _ _)
  let L := (C + R) * T
  let B := R + C * (T ^ β + 1)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨T + L + B + 1, by linarith, ?_⟩
  intro t U ht hlo hhi
  have htT : t ≤ T := by
    by_cases ht1 : t ≤ 1
    · exact ht1.trans (le_max_right _ _)
    have ht1' : 1 ≤ t := (lt_of_not_ge ht1).le
    have hβpow : t ^ β ≤ t ^ max β 1 :=
      Real.rpow_le_rpow_of_exponent_le ht1' (le_max_left _ _)
    have hlin : t ≤ t ^ max β 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le ht1' (le_max_right β 1)
    have hpow : t ^ (β + 1) ≤ C * (2 * C + R) * (t ^ max β 1 + 1) := by
      have hfirst : t ^ (β + 1) ≤
          (R + C * (t ^ β + 1) + (C + R) * t) * C :=
        (div_le_iff₀ hC).1 (by linarith)
      calc
        _ ≤ (R + C * (t ^ β + 1) + (C + R) * t) * C := hfirst
        _ ≤ (R + C * (t ^ max β 1 + 1) + (C + R) * t ^ max β 1) * C := by
          gcongr
        _ ≤ C * (2 * C + R) * (t ^ max β 1 + 1) := by nlinarith
    exact (hM t ht hpow).trans (le_max_left _ _)
  have hUlo : -L ≤ U := by
    have hp : 0 ≤ t ^ (β + 1) / C := by positivity
    have hm := mul_le_mul_of_nonneg_left htT (show 0 ≤ C + R by positivity)
    dsimp [L]
    linarith
  have hUhi : U ≤ B := by
    refine hhi.trans ?_
    dsimp [B]
    gcongr
  have habs : |U| ≤ L + B := abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨by linarith, by linarith⟩

section Estimates
variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH : Point d → Point d → ℝ → Point d} {V : Field d}

private lemma density_power_norm (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    lpNorm (fun x => ‖densityRep hpow w x‖ ^ hpow.β)
      (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) = ‖w.1‖ ^ hpow.β := by
  rw [lpNorm_norm_rpow_cube (memLp_densityRep hpow w).aestronglyMeasurable hpow.hβ,
    mul_comm, ofReal_beta_mul_betaBar' hpow.hβ]
  simp only [lpNorm, eLpNorm_densityRep, ← Lp.norm_def]

private lemma density_power_memLp (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    MemLp (fun x => ‖densityRep hpow w x‖ ^ hpow.β)
      (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) := by
  rw [memLp_iff, eLpNorm_norm_rpow _ (memLp_densityRep hpow w).aestronglyMeasurable hpow.hβ,
    mul_comm, ofReal_beta_mul_betaBar' hpow.hβ]
  exact ENNReal.rpow_lt_top_of_nonneg hpow.hβ.le (memLp_densityRep hpow w).eLpNorm_ne_top

/-- The energy identity bounds the mean below, with only a linear density error. -/
theorem mean_lower_of_vi_of_regularizer (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {J : X hpow → StrongDual ℝ (X hpow)} {ε : ℝ} (hε : 0 ≤ ε) {w : X hpow}
    (hw : w ∈ K hpow) (hJw : 0 ≤ J w w)
    (hvi : ∀ v ∈ K hpow, 0 ≤ (A hmon hpow hV + ε • J) w (v - w)) :
    ‖w.1‖ ^ betaBar hpow.β / hpow.C -
      (hpow.C + lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d)) * ‖w.1‖ ≤
        ∫ x, valueRep hpow w x ∂cubeMeasure d := by
  obtain ⟨hu, hH, hJ, hVm⟩ := integrable_energy_terms hmon hpow hV hw
  have hm := (memLp_densityRep hpow w).integrable (densityExponentFact hpow).out
  have hlag := integral_mono_ae
    (((integrable_densityRep_rpow hpow hw).div_const hpow.C).sub (hm.const_mul hpow.C))
    (hJ.sub hH) (by
      filter_upwards [lagrangian_lower hmon hpow, densityRep_nonneg hpow hw]
        with x hx hmx
      exact hx (gradientRep hpow w x) (densityRep hpow w x) hmx)
  simp only [Pi.sub_apply] at hlag
  rw [integral_sub ((integrable_densityRep_rpow hpow hw).div_const hpow.C)
      (hm.const_mul hpow.C), integral_div, integral_densityRep_rpow hpow hw,
    integral_const_mul, integral_sub hJ hH] at hlag
  have henergy := (energy_identity_of_vi_of_regularizer hmon hpow hV hw hvi).2
  dsimp only at henergy
  have he₁ := integral_add ((hu.neg.sub hH).add hJ) hVm
  have he₂ := integral_add (hu.neg.sub hH) hJ
  have he₃ := integral_sub hu.neg hH
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at he₁ he₂ he₃
  rw [he₁, he₂, he₃, integral_neg] at henergy
  have hreg : 0 ≤ ε * J w w := mul_nonneg hε hJw
  have hmnorm : (∫ x, densityRep hpow w x ∂cubeMeasure d) ≤ ‖w.1‖ := by
    have hb := integral_abs_le_lpNorm (memLp_densityRep hpow w)
      (densityExponentFact hpow).out
    have he : (∫ x, |densityRep hpow w x| ∂cubeMeasure d) =
        ∫ x, densityRep hpow w x ∂cubeMeasure d :=
      integral_congr_ae ((densityRep_nonneg hpow hw).mono fun _ hx => abs_of_nonneg hx)
    simpa only [he, lpNorm, eLpNorm_densityRep, ← Lp.norm_def] using hb
  have hVmnorm := integral_mul_bound (betaBar_holderConjugate hpow.hβ).symm hV
    (memLp_densityRep hpow w)
  simp only [lpNorm, eLpNorm_densityRep, ← Lp.norm_def] at hVmnorm
  have hlowVm := (abs_le.mp hVmnorm).1
  have hCm := mul_le_mul_of_nonneg_left hmnorm hpow.hC.le
  change _ - (hpow.C + (eLpNorm V _ _).toReal) * _ ≤ _
  linarith

/-- The Hamilton–Jacobi inequality bounds the mean by a lower density power. -/
theorem mean_upper_of_vi_of_regularizer (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {J : X hpow → StrongDual ℝ (X hpow)} {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hJ0 : ∀ η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d), J w (η, 0) = 0)
    (hvi : ∀ v ∈ K hpow, 0 ≤ (A hmon hpow hV + ε • J) w (v - w)) :
    (∫ x, valueRep hpow w x ∂cubeMeasure d) ≤
      lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) +
        hpow.C * (‖w.1‖ ^ hpow.β + 1) := by
  have hq : 1 ≤ ENNReal.ofReal (betaBar' hpow.β) :=
    ENNReal.one_le_ofReal.mpr (betaBar'_gt_one hpow.hβ).le
  have hm := (density_power_memLp hpow w).integrable hq
  have hVint := hV.integrable hq
  have hpoint : ∀ᵐ x ∂cubeMeasure d, valueRep hpow w x ≤
      |V x| + hpow.C * (‖densityRep hpow w x‖ ^ hpow.β + 1) := by
    filter_upwards [hjb_inequality_of_vi_of_regularizer hmon hpow hV hw hJ0 hvi,
      hamiltonian_fin_lower hmon hpow, densityRep_nonneg hpow hw] with x hj hH hm
    have hlow := hH (gradientRep hpow w x) (densityRep hpow w x) hm
    rw [Real.norm_eq_abs, abs_of_nonneg hm]
    have hn : 0 ≤ ‖gradientRep hpow w x‖ ^ hpow.α / hpow.C :=
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hpow.hC.le
    linarith [le_abs_self (V x)]
  have hi := integral_mono_ae
    ((memLp_valueRep hpow w).integrable (gradientExponentFact hpow).out)
    (hVint.norm.add ((hm.add (integrable_const 1)).const_mul hpow.C)) hpoint
  simp only [Pi.add_apply] at hi
  have he := integral_add hVint.norm ((hm.add (integrable_const 1)).const_mul hpow.C)
  simp only [Pi.add_apply] at he
  rw [he, integral_const_mul, integral_add hm (integrable_const 1)] at hi
  simp only [integral_const, Measure.real, cubeMeasure_univ, ENNReal.toReal_one,
    one_smul, Real.norm_eq_abs] at hi
  have hmnorm := integral_abs_le_lpNorm (density_power_memLp hpow w) hq
  simp only [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), density_power_norm]
    at hmnorm
  simp only [Real.norm_eq_abs] at hmnorm
  have hVnorm := integral_abs_le_lpNorm hV hq
  nlinarith [mul_le_mul_of_nonneg_left hmnorm hpow.hC.le]

/-- The coercive Hamiltonian bound controls the pointwise sup norm of the gradient. -/
theorem gradient_pointwise_of_vi_of_regularizer (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {J : X hpow → StrongDual ℝ (X hpow)} {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hJ0 : ∀ η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d), J w (η, 0) = 0)
    (hvi : ∀ v ∈ K hpow, 0 ≤ (A hmon hpow hV + ε • J) w (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, ‖gradientRep hpow w x‖ ^ hpow.α ≤
      (hpow.C * (hpow.C + 1)) *
        (‖densityRep hpow w x‖ ^ hpow.β + |valueRep hpow w x| + |V x| + 1) := by
  filter_upwards [hjb_inequality_of_vi_of_regularizer hmon hpow hV hw hJ0 hvi,
    hamiltonian_fin_lower hmon hpow, densityRep_nonneg hpow hw] with x hj hH hm
  have hlow := hH (gradientRep hpow w x) (densityRep hpow w x) hm
  have hb : ‖gradientRep hpow w x‖ ^ hpow.α ≤
      (|valueRep hpow w x| + |V x| + hpow.C * (densityRep hpow w x ^ hpow.β + 1)) *
        hpow.C := (div_le_iff₀ hpow.hC).1 (by
      linarith [neg_le_abs (valueRep hpow w x), le_abs_self (V x)])
  rw [Real.norm_eq_abs, abs_of_nonneg hm]
  have hp := Real.rpow_nonneg hm hpow.β
  have hC := hpow.hC.le
  nlinarith [mul_nonneg hC hp, mul_nonneg (mul_nonneg hC hC)
    (add_nonneg (abs_nonneg (valueRep hpow w x)) (abs_nonneg (V x)))]

/-- Poincaré bounds the value norm by the coordinate-gradient norm and the cube mean. -/
theorem value_norm_le_gradient_mean (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    ‖Torus.value w.2‖ ≤
      (d : ℝ) ^ 2 * ‖fun i => Torus.gradient i w.2‖ +
        |∫ x, valueRep hpow w x ∂cubeMeasure d| := by
  have hp : ENNReal.ofReal (gammaBar hpow.α hpow.β) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr
      (zero_lt_one.trans (gammaBar_gt_one hpow.hα hpow.hβ))).ne'
  have hmean : TorusPoincare.mean w.2 =
      ∫ x, valueRep hpow w x ∂cubeMeasure d := by
    rw [TorusPoincare.mean_apply, ← cubeToTorus_valueRep hpow w]
    exact cubeToTorus_integral _
  have hc :
      ‖Torus.value (Torus.const d (ENNReal.ofReal (gammaBar hpow.α hpow.β)) 1)‖ = 1 := by
    rw [Torus.value_const_eq,
      Lp.norm_const (ENNReal.ofReal (gammaBar hpow.α hpow.β))
        (torusMeasure d) (1 : ℝ) hp]
    simp
  have htriangle : ‖Torus.value w.2‖ ≤
      ‖TorusPoincare.centeredValue w.2‖ + |TorusPoincare.mean w.2| := by
    calc
      _ = ‖TorusPoincare.centeredValue w.2 + TorusPoincare.mean w.2 •
          Torus.value (Torus.const d (ENNReal.ofReal (gammaBar hpow.α hpow.β)) 1)‖ := by
        congr 1
        simp [TorusPoincare.centeredValue]
      _ ≤ ‖TorusPoincare.centeredValue w.2‖ + ‖TorusPoincare.mean w.2 •
          Torus.value (Torus.const d (ENNReal.ofReal (gammaBar hpow.α hpow.β)) 1)‖ :=
        norm_add_le _ _
      _ = _ := by rw [norm_smul, hc, mul_one, Real.norm_eq_abs]
  have hsum : (∑ i : Fin d, ‖Torus.gradient i w.2‖) ≤
      (d : ℝ) * ‖fun i => Torus.gradient i w.2‖ := by
    calc
      _ ≤ ∑ _i : Fin d, ‖fun i => Torus.gradient i w.2‖ :=
        Finset.sum_le_sum fun i _ => norm_le_pi_norm (fun i => Torus.gradient i w.2) i
      _ = _ := by simp
  have hcenter : ‖TorusPoincare.centeredValue w.2‖ ≤
      (d : ℝ) ^ 2 * ‖fun i => Torus.gradient i w.2‖ := by
    calc
      _ ≤ (d : ℝ) * ∑ i : Fin d, ‖Torus.gradient i w.2‖ :=
        TorusPoincare.poincare ENNReal.ofReal_ne_top w.2
      _ ≤ (d : ℝ) * ((d : ℝ) * ‖fun i => Torus.gradient i w.2‖) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg d)
      _ = _ := by ring
  rw [hmean] at htriangle
  exact htriangle.trans (add_le_add hcenter le_rfl)

/-- The full Sobolev norm is controlled by the coordinate-gradient norm and the mean. -/
theorem sobolev_norm_le_gradient_mean (hpow : HypothesisPowerGrowth H DpH) (w : X hpow) :
    ‖w.2‖ ≤
      ((d : ℝ) ^ 2 + 1) * ‖fun i => Torus.gradient i w.2‖ +
        |∫ x, valueRep hpow w x ∂cubeMeasure d| := by
  rw [Torus.norm_eq]
  apply max_le
  · have h := value_norm_le_gradient_mean hpow w
    nlinarith [norm_nonneg (fun i => Torus.gradient i w.2)]
  · have hn : 0 ≤ (d : ℝ) ^ 2 * ‖fun i => Torus.gradient i w.2‖ :=
      mul_nonneg (sq_nonneg _) (norm_nonneg _)
    nlinarith [abs_nonneg (∫ x, valueRep hpow w x ∂cubeMeasure d)]

/-- The dual density norm of the HJB estimate controls each gradient coordinate. -/
theorem gradient_norm_rpow_le_of_vi_of_regularizer (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {J : X hpow → StrongDual ℝ (X hpow)} {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hJ0 : ∀ η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d), J w (η, 0) = 0)
    (hvi : ∀ v ∈ K hpow, 0 ≤ (A hmon hpow hV + ε • J) w (v - w))
    (i : Fin d) :
    ‖Torus.gradient i w.2‖ ^ hpow.α ≤ (hpow.C * (hpow.C + 1)) *
      (‖w.1‖ ^ hpow.β + ‖Torus.value w.2‖ +
        lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) + 1) := by
  let q := ENNReal.ofReal (betaBar' hpow.β)
  let c := hpow.C * (hpow.C + 1)
  let S : Field d := fun x => ‖densityRep hpow w x‖ ^ hpow.β +
    |valueRep hpow w x| + |V x| + 1
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr (betaBar'_gt_one hpow.hβ).le
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hc : 0 ≤ c := mul_nonneg hpow.hC.le (by linarith [hpow.hC])
  have hm := density_power_memLp hpow w
  have hu := memLp_valueRep_densityDual hpow w
  have hS : MemLp S q (cubeMeasure d) := ((hm.add hu.norm).add hV.norm).add (memLp_const 1)
  have hg := memLp_gradientRep hpow w i
  have hga : AEStronglyMeasurable
      (fun x => ‖gradientRep hpow w x i‖ ^ hpow.α) (cubeMeasure d) :=
    (hg.aestronglyMeasurable.norm.aemeasurable.pow_const hpow.α).aestronglyMeasurable
  have hpoint : ∀ᵐ x ∂cubeMeasure d, ‖‖gradientRep hpow w x i‖ ^ hpow.α‖ ≤ c * S x := by
    filter_upwards [gradient_pointwise_of_vi_of_regularizer hmon hpow hV hw hJ0 hvi] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (Real.rpow_le_rpow (norm_nonneg _) (norm_le_pi_norm _ i)
      (zero_lt_one.trans hpow.hα).le).trans hx
  have hmono : lpNorm (fun x => ‖gradientRep hpow w x i‖ ^ hpow.α) q (cubeMeasure d) ≤
      lpNorm (fun x => c * S x) q (cubeMeasure d) :=
    ENNReal.toReal_mono (hS.const_mul c).eLpNorm_ne_top
      (eLpNorm_mono_ae_real hga hpoint)
  have hleft : lpNorm (fun x => ‖gradientRep hpow w x i‖ ^ hpow.α) q (cubeMeasure d) =
      ‖Torus.gradient i w.2‖ ^ hpow.α := by
    rw [lpNorm_norm_rpow_cube hg.aestronglyMeasurable (zero_lt_one.trans hpow.hα),
      mul_comm, ← ofReal_gammaBar_eq hpow.hα]
    simp only [lpNorm, eLpNorm_gradientRep, ← Lp.norm_def]
  have hscalar : lpNorm (fun x => c * S x) q (cubeMeasure d) =
      c * lpNorm S q (cubeMeasure d) := by
    simpa only [Pi.smul_def, smul_eq_mul, coe_nnnorm, Real.norm_of_nonneg hc]
      using lpNorm_const_smul c S (cubeMeasure d) (p := q)
  have hsum₁ := lpNorm_add_le hm (g := fun x => |valueRep hpow w x|) hq
  have hsum₂ := lpNorm_add_le (hm.add hu.norm) (g := fun x => |V x|) hq
  have hsum₃ := lpNorm_add_le ((hm.add hu.norm).add hV.norm) (g := fun _ => 1) hq
  have hone : lpNorm (fun _ : Point d => (1 : ℝ)) q (cubeMeasure d) = 1 := by
    simp [lpNorm_const' hq0 ENNReal.ofReal_ne_top]
  have hsum : lpNorm S q (cubeMeasure d) ≤ ‖w.1‖ ^ hpow.β +
      lpNorm (valueRep hpow w) q (cubeMeasure d) + lpNorm V q (cubeMeasure d) + 1 := by
    dsimp only [q] at hone ⊢
    simp only [Pi.add_def, ← Real.norm_eq_abs, density_power_norm,
      lpNorm_norm hu.aestronglyMeasurable, lpNorm_norm hV.aestronglyMeasurable,
      hone] at hsum₁ hsum₂ hsum₃
    dsimp only [S]
    simp only [← Real.norm_eq_abs]
    linarith
  have huincl : lpNorm (valueRep hpow w) q (cubeMeasure d) ≤ ‖Torus.value w.2‖ := by
    have h := lpNorm_mono_exponent_cube (memLp_valueRep hpow w)
      (ENNReal.ofReal_le_ofReal (betaBar'_le_gammaBar hpow))
    simpa only [lpNorm, eLpNorm_valueRep, ← Lp.norm_def] using h
  rw [hleft, hscalar] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left (by linarith) hc)

/-- The energy identity bounds the mean below, with only a linear density error. -/
theorem mean_lower_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} (hε : 0 ≤ ε) {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    ‖w.1‖ ^ betaBar hpow.β / hpow.C -
      (hpow.C + lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d)) * ‖w.1‖ ≤
        ∫ x, valueRep hpow w x ∂cubeMeasure d :=
  mean_lower_of_vi_of_regularizer (J := valueRegularizer hpow) hmon hpow hV hε hw
    (valueRegularizer_self_nonneg hpow w) hvi

/-- The Hamilton–Jacobi inequality bounds the mean by a lower density power. -/
theorem mean_upper_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    (∫ x, valueRep hpow w x ∂cubeMeasure d) ≤
      lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) +
        hpow.C * (‖w.1‖ ^ hpow.β + 1) :=
  mean_upper_of_vi_of_regularizer (J := valueRegularizer hpow) hmon hpow hV hw
    (valueRegularizer_apply_density hpow w) hvi

/-- The coercive Hamiltonian bound controls the pointwise sup norm of the gradient. -/
theorem gradient_pointwise_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, ‖gradientRep hpow w x‖ ^ hpow.α ≤
      (hpow.C * (hpow.C + 1)) *
        (‖densityRep hpow w x‖ ^ hpow.β + |valueRep hpow w x| + |V x| + 1) :=
  gradient_pointwise_of_vi_of_regularizer (J := valueRegularizer hpow) hmon hpow hV hw
    (valueRegularizer_apply_density hpow w) hvi

/-- The dual density norm of the HJB estimate controls each gradient coordinate. -/
theorem gradient_norm_rpow_le_of_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {ε : ℝ} {w : X hpow} (hw : w ∈ K hpow)
    (hvi : ∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w))
    (i : Fin d) :
    ‖Torus.gradient i w.2‖ ^ hpow.α ≤ (hpow.C * (hpow.C + 1)) *
      (‖w.1‖ ^ hpow.β + ‖Torus.value w.2‖ +
        lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) + 1) :=
  gradient_norm_rpow_le_of_vi_of_regularizer (J := valueRegularizer hpow) hmon hpow hV hw
    (valueRegularizer_apply_density hpow w) hvi i

end Estimates

/-- Uniform energy and product-norm bounds for any regularizer that ignores densities and is
nonnegative on the diagonal at the solution. -/
theorem uniform_estimates_of_regularizer (d : ℕ) {C α β R : ℝ}
    (hC : 0 < C) (hα : 1 < α) (hβ : 0 < β) (hR : 0 ≤ R) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (H : Point d → Point d → ℝ → ℝ) (DpH : Point d → Point d → ℝ → Point d)
        (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH),
        hpow.C = C → hpow.α = α → hpow.β = β →
        ∀ (V : Field d) (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V),
          lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) ≤ R →
          ∀ (J : X hpow → StrongDual ℝ (X hpow)) (ε : ℝ), 0 ≤ ε → ∀ w ∈ K hpow,
            (∀ η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d),
              J w (η, 0) = 0) →
            0 ≤ J w w →
            (∀ v ∈ K hpow, 0 ≤ (A hmon hpow hV + ε • J) w (v - w)) →
            ‖w.1‖ ^ betaBar hpow.β + ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ C₀ ∧
              ‖w‖ ≤ C₀ := by
  obtain ⟨D, hD, hden⟩ := exists_density_mean_bound hβ hC hR
  let k := C * (C + 1)
  let E := D ^ β + D + R + 1
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hc : 0 ≤ k * (E + (d : ℝ) ^ 2) := by positivity
  obtain ⟨M, hM, hgrad⟩ := exists_bound_of_rpow_le zero_lt_one hα hc
  let B := D + ((d : ℝ) ^ 2 + 1) * M
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B + (B ^ betaBar β + B ^ gammaBar α β), by positivity, ?_⟩
  intro H DpH hmon hpow hCeq hαeq hβeq V hV hVR J ε hε w hw hJ0 hJw hvi
  have hlo := mean_lower_of_vi_of_regularizer hmon hpow hV hε hw hJw hvi
  have hhi := mean_upper_of_vi_of_regularizer hmon hpow hV hw hJ0 hvi
  simp only [hCeq, hβeq, betaBar] at hlo
  simp only [hCeq, hβeq] at hhi
  have hVR' : lpNorm V (ENNReal.ofReal (betaBar' β)) (cubeMeasure d) ≤ R := by
    simpa only [hβeq] using hVR
  obtain ⟨hmD, huD⟩ := hden ‖w.1‖ (∫ x, valueRep hpow w x ∂cubeMeasure d)
    (norm_nonneg _) ((sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hVR') (norm_nonneg w.1))).trans hlo)
    (by linarith)
  let G := ‖fun i => Torus.gradient i w.2‖
  have hG : 0 ≤ G := norm_nonneg _
  have huG : ‖Torus.value w.2‖ ≤ (d : ℝ) ^ 2 * G + D :=
    (value_norm_le_gradient_mean hpow w).trans (add_le_add le_rfl huD)
  have hmβ : ‖w.1‖ ^ β ≤ D ^ β := Real.rpow_le_rpow (norm_nonneg _) hmD hβ.le
  have hcoord (i : Fin d) : ‖Torus.gradient i w.2‖ ^ α ≤
      (k * (E + (d : ℝ) ^ 2)) * (G ^ (1 : ℝ) + 1) := by
    have h := gradient_norm_rpow_le_of_vi_of_regularizer hmon hpow hV hw hJ0 hvi i
    simp only [hCeq, hαeq, hβeq] at h
    rw [Real.rpow_one]
    calc
      _ ≤ k * (‖w.1‖ ^ β + ‖Torus.value w.2‖ +
          lpNorm V (ENNReal.ofReal (betaBar' β)) (cubeMeasure d) + 1) := h
      _ ≤ k * (E + (d : ℝ) ^ 2 * G) := by
        apply mul_le_mul_of_nonneg_left _ hk
        dsimp only [E]
        linarith
      _ ≤ k * ((E + (d : ℝ) ^ 2) * (G + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hk
        nlinarith [mul_nonneg hE hG, sq_nonneg (d : ℝ)]
      _ = _ := by ring
  have hGM : G ≤ M := by
    rcases isEmpty_or_nonempty (Fin d) with h | h
    · have hz : (fun i : Fin d => Torus.gradient i w.2) = 0 := Subsingleton.elim _ _
      simpa only [G, hz, norm_zero] using hM.le
    · obtain ⟨i, hi⟩ := (IsGreatest.pi_norm (fun i : Fin d => Torus.gradient i w.2)).1
      apply hgrad G hG
      simpa only [hi] using hcoord i
  have huB : ‖w.2‖ ≤ B := by
    have h := sobolev_norm_le_gradient_mean hpow w
    have hgM := mul_le_mul_of_nonneg_left hGM (by positivity : 0 ≤ (d : ℝ) ^ 2 + 1)
    change ‖w.2‖ ≤ D + ((d : ℝ) ^ 2 + 1) * M
    linarith
  have hmB : ‖w.1‖ ≤ B := hmD.trans (le_add_of_nonneg_right (by positivity))
  have hwB : ‖w‖ ≤ B := max_le hmB huB
  have henergy : ‖w.1‖ ^ betaBar hpow.β + ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤
      B ^ betaBar β + B ^ gammaBar α β := by
    simp only [hαeq, hβeq]
    exact add_le_add
      (Real.rpow_le_rpow (norm_nonneg _) hmB (zero_lt_one.trans (betaBar_gt_one hβ)).le)
      (Real.rpow_le_rpow (norm_nonneg _) huB
        (zero_lt_one.trans (gammaBar_gt_one hα hβ)).le)
  exact ⟨henergy.trans (le_add_of_nonneg_left hB.le),
    hwB.trans (le_add_of_nonneg_right (by positivity))⟩

/-- Uniform energy and product-norm bounds, with only the displayed numerical dependence. -/
theorem uniform_estimates (d : ℕ) {C α β R : ℝ}
    (hC : 0 < C) (hα : 1 < α) (hβ : 0 < β) (hR : 0 ≤ R) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (H : Point d → Point d → ℝ → ℝ) (DpH : Point d → Point d → ℝ → Point d)
        (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH),
        hpow.C = C → hpow.α = α → hpow.β = β →
        ∀ (V : Field d) (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V),
          lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) ≤ R →
          ∀ ε : ℝ, 0 ≤ ε → ∀ w ∈ K hpow,
            (∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) →
            ‖w.1‖ ^ betaBar hpow.β + ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ C₀ ∧
              ‖w‖ ≤ C₀ := by
  obtain ⟨C₀, hC₀, hbound⟩ := uniform_estimates_of_regularizer d hC hα hβ hR
  refine ⟨C₀, hC₀, ?_⟩
  intro H DpH hmon hpow hCeq hαeq hβeq V hV hVR ε hε w hw hvi
  exact hbound H DpH hmon hpow hCeq hαeq hβeq V hV hVR (valueRegularizer hpow) ε hε w hw
    (valueRegularizer_apply_density hpow w) (valueRegularizer_self_nonneg hpow w) hvi

/-- The uniform bound for the coordinatewise value regularizer. -/
theorem uniform_estimates_coordinate (d : ℕ) {C α β R : ℝ}
    (hC : 0 < C) (hα : 1 < α) (hβ : 0 < β) (hR : 0 ≤ R) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (H : Point d → Point d → ℝ → ℝ) (DpH : Point d → Point d → ℝ → Point d)
        (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH),
        hpow.C = C → hpow.α = α → hpow.β = β →
        ∀ (V : Field d) (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V),
          lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) ≤ R →
          ∀ ε : ℝ, 0 ≤ ε → ∀ w ∈ K hpow,
            (∀ v ∈ K hpow,
              0 ≤ (A hmon hpow hV + ε • coordinateValueRegularizer hpow) w (v - w)) →
            ‖w.1‖ ^ betaBar hpow.β + ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ C₀ ∧
              ‖w‖ ≤ C₀ := by
  obtain ⟨C₀, hC₀, hbound⟩ := uniform_estimates_of_regularizer d hC hα hβ hR
  refine ⟨C₀, hC₀, ?_⟩
  intro H DpH hmon hpow hCeq hαeq hβeq V hV hVR ε hε w hw hvi
  exact hbound H DpH hmon hpow hCeq hαeq hβeq V hV hVR (coordinateValueRegularizer hpow) ε hε w
    hw (coordinateValueRegularizer_apply_density hpow w)
    (coordinateValueRegularizer_self_nonneg hpow w) hvi


section Corollaries
variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH : Point d → Point d → ℝ → Point d} {V : Field d}

/-- Fixed data give one bound for every nonnegative regularization and every solution. -/
theorem exists_uniform_vi_bound (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ w ∈ K hpow,
      (∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) →
      ‖w.1‖ ^ betaBar hpow.β + ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ C₀ ∧ ‖w‖ ≤ C₀ := by
  obtain ⟨C₀, hC₀, hbound⟩ := uniform_estimates d hpow.hC hpow.hα hpow.hβ
    (lpNorm_nonneg (f := V) (p := ENNReal.ofReal (betaBar' hpow.β)) (μ := cubeMeasure d))
  exact ⟨C₀, hC₀, hbound H DpH hmon hpow rfl rfl rfl V hV le_rfl⟩

/-- Fixed data give one bound for every nonnegative regularization and every solution, for any
regularizer `J` that ignores densities and is nonnegative on the diagonal at solutions. -/
theorem exists_uniform_vi_bound_of_regularizer (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    (J : X hpow → StrongDual ℝ (X hpow)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ w ∈ K hpow,
      (∀ η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d), J w (η, 0) = 0) →
      0 ≤ J w w →
      (∀ v ∈ K hpow, 0 ≤ (A hmon hpow hV + ε • J) w (v - w)) →
      ‖w.1‖ ^ betaBar hpow.β + ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ C₀ ∧ ‖w‖ ≤ C₀ := by
  obtain ⟨C₀, hC₀, hbound⟩ := uniform_estimates_of_regularizer d hpow.hC hpow.hα hpow.hβ
    (lpNorm_nonneg (f := V) (p := ENNReal.ofReal (betaBar' hpow.β)) (μ := cubeMeasure d))
  exact ⟨C₀, hC₀, fun ε hε w hw hJ0 hJw hvi =>
    hbound H DpH hmon hpow rfl rfl rfl V hV le_rfl J ε hε w hw hJ0 hJw hvi⟩

/-- Every sequence of reciprocal-parameter variational solutions is bounded in `X`. -/
theorem isBounded_regularized_vi_sequence (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    {w : ℕ → X hpow}
    (hw : ∀ n, w n ∈ K hpow ∧ ∀ v ∈ K hpow,
      0 ≤ regularizedOperator hmon hpow hV (1 / ((n : ℝ) + 1)) (w n) (v - w n)) :
    Bornology.IsBounded (Set.range w) := by
  obtain ⟨C₀, _, hbound⟩ := exists_uniform_vi_bound hmon hpow hV
  refine isBounded_iff_forall_norm_le.mpr ⟨C₀, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (hbound _ (by positivity) (w n) (hw n).1 (hw n).2).2

/-- The reciprocal-parameter solutions can be chosen as a bounded sequence in `X`. -/
theorem exists_bounded_regularized_vi_sequence (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    ∃ w : ℕ → X hpow, Bornology.IsBounded (Set.range w) ∧
      ∀ n, w n ∈ K hpow ∧ ∀ v ∈ K hpow,
        0 ≤ regularizedOperator hmon hpow hV (1 / ((n : ℝ) + 1)) (w n) (v - w n) := by
  obtain ⟨w, hw⟩ := exists_regularized_vi_sequence hmon hpow hV
  exact ⟨w, isBounded_regularized_vi_sequence hmon hpow hV hw, hw⟩

end Corollaries

end

end MFG.Weak.PowerGrowth
