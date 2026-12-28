/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.MatherCalibration
import PDEBase.HamiltonJacobi.CellProblemExistence

/-!
# Uniform second-difference bound on the projected Mather set (Theorem 7.15)

Helper file for `PDEBase.Control.MatherMeasures`: formalizes Theorem 7.15 (`thm: Lipschitz
graph thm 1`, `chapter-weakkam.tex`, lines 516–523, proof lines 526–573) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*: there is a constant `C` depending only on `L`
such that every continuous periodic cell solution `u` satisfies
`|u(x + h) + u(x - h) - 2 u(x)| ≤ C |h|²` for all `x ∈ projectedMatherSet L` and `h ∈ ℝⁿ`.

## Proof outline

1. Every continuous periodic cell solution has `c = H̄(0)`
   (`effectiveHamiltonian_eq_of_isCellConstant`), hence a uniform Lipschitz constant `K` depending
   only on `L` (`exists_uniform_lipschitz_cellSolution`).
2. By Lemma 7.13, `matherSet L` lies in `{H = H̄(0)}`, so energy conservation bounds the speed
   of orbits in `matherSet L` by a constant `R₀` depending only on `L`
   (`exists_speed_bound_matherSet`).
3. Periodicity and `C²` regularity of `L` give a quadratic Taylor remainder bound
   `exists_taylor_bound_L` on `ℝⁿ × B̄(0, R₀ + 1)`, hence a symmetric second-difference bound
   `sym_taylor_bound_L`.
4. For `|h| ≥ 1`, the Lipschitz bound gives `|u(x + h) + u(x - h) - 2 u(x)| ≤ 2 K |h| ≤ 2 K |h|²`.
   For `|h| < 1`, comparing `action_inequality_Icc` along `x(s) ± (1 - s) h` on `[0, 1]` and
   `x(s) ± (1 + s) h` on `[-1, 0]` against calibration of `x(s)` (Lemma 7.12) gives the lower and
   upper bounds (using the corrected form of line 567, `∫_{-1}^0` and `+`, row 76 of
   `paper_registry/misprints/Tran2021.md`).

## Main declarations

* `PDEBase.Control.exists_uniform_lipschitz_cellSolution`
* `PDEBase.Control.exists_speed_bound_matherSet`
* `PDEBase.Control.exists_taylor_bound_L`
* `PDEBase.Control.secondDifference_le_projectedMatherSet_aux`: Theorem 7.15.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology intervalIntegral

open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.Control

open AnalysisBase.Domains PDEBase.HamiltonJacobi

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-- Every continuous `ℤⁿ`-periodic cell solution `u` of `H(x, Du) = c` for `H = hamOfTonelli L`
shares a Lipschitz constant `K` depending only on `L`. -/
lemma exists_uniform_lipschitz_cellSolution (hL : IsPeriodicTonelli L θ) :
    ∃ K : ℝ≥0, ∀ (c : ℝ) (u : Euc n → ℝ), Continuous u → IsPeriodic u →
      IsCellSolution (hamOfTonelli L) 0 c u → LipschitzWith K u := by
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  let c₀ : ℝ := effectiveHamiltonian hH 0
  obtain ⟨R, hR⟩ := hH.coercive (c₀ + 1)
  refine ⟨R.toNNReal, fun c u hu_cont hu_per hu => ?_⟩
  have hc_eq : c = c₀ :=
    (effectiveHamiltonian_eq_of_isCellConstant hH 0 ⟨u, hu_cont, hu_per, hu⟩).symm
  refine AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le hu_cont
    fun y q hq => ?_
  have h1 : hamOfTonelli L y (0 + q) - c ≤ 0 := hu.1.le_zero trivial hq
  rw [zero_add, hc_eq] at h1
  have h2 : ‖q‖ < R := by
    by_contra hnot
    have := hR y q (not_lt.mp hnot)
    linarith
  exact h2.le.trans (Real.le_coe_toNNReal R)

/-- Every orbit starting in `matherSet L` has speed bounded by a constant `R₀ ≥ 0` depending only
on `L`. -/
lemma exists_speed_bound_matherSet (hL : IsPeriodicTonelli L θ) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ z ∈ matherSet L, ∀ s : ℝ, ‖(eulerLagrangeFlow L s z).2‖ ≤ R₀ := by
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  let c₀ : ℝ := effectiveHamiltonian hH 0
  have hc₀ : IsCellConstant (hamOfTonelli L) 0 c₀ := isCellConstant_effectiveHamiltonian hH 0
  obtain ⟨P₀, hP₀_nonneg, hP₀⟩ := exists_bound_of_energy_le hL c₀
  obtain ⟨B, hB⟩ := exists_bound_periodic_prod (hL.contDiff.continuous)
    (fun k y v => hL.periodic v k y) 0
  have hL0_bdd : ∀ y : Euc n, |L y 0| ≤ max B 0 := fun y =>
    (by simpa using hB y 0 (by simp : ‖(0 : Euc n)‖ ≤ 0) : |L y 0| ≤ B).trans (le_max_left _ _)
  let R₀ : ℝ := Real.sqrt (2 * (c₀ + max B 0) / θ + 1)
  refine ⟨R₀, Real.sqrt_nonneg _, fun z hz s => ?_⟩
  have hz_energy : hamOfTonelli L z.1 (DvL L z.1 z.2) = c₀ :=
    matherSet_subset_energyLevel_aux hL hc₀ hz
  obtain ⟨γ, ⟨hγ, hγ0, hγd0⟩, -⟩ := existsUnique_eulerLagrangeCurve hL z
  have hflow_eq : ∀ t, eulerLagrangeFlow L t z = (γ t, deriv γ t) :=
    eulerLagrangeFlow_eq hL hγ hγ0 hγd0
  rw [hflow_eq s]
  change ‖deriv γ s‖ ≤ R₀
  have hE := energy_const_of_hasDerivAt hL (c := fun _ => (1 : ℝ))
    (fun t => by simpa only [one_smul] using hasDerivAt_momentumCurve hL hγ t) s
  simp only at hE
  rw [hγ0, hγd0, hz_energy] at hE
  have hcoerc := coercive_hamOfTonelli hL (γ s) (DvL L (γ s) (deriv γ s))
  rw [velOfMom_DvL' hL, hE] at hcoerc
  have hL_ub : L (γ s) 0 ≤ max B 0 := (abs_le.1 (hL0_bdd (γ s))).2
  have hθ := hL.theta_pos
  have hsq : ‖deriv γ s‖ ^ 2 ≤ 2 * (c₀ + max B 0) / θ + 1 := by
    have h1 : θ * ‖deriv γ s‖ ^ 2 / 2 ≤ c₀ + max B 0 := by linarith
    have h2 : ‖deriv γ s‖ ^ 2 ≤ 2 * (c₀ + max B 0) / θ := by
      rw [← sub_nonneg]
      have : 2 * (c₀ + max B 0) / θ - ‖deriv γ s‖ ^ 2 =
          (2 / θ) * (c₀ + max B 0 - θ * ‖deriv γ s‖ ^ 2 / 2) := by
        field_simp
      rw [this]
      exact mul_nonneg (by positivity) (by linarith)
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- First derivative of `Function.uncurry L` expressed in terms of `DxL` and `DvL`. -/
lemma fderiv_uncurry_L (hL : IsPeriodicTonelli L θ) (a b w₁ w₂ : Euc n) :
    fderiv ℝ (Function.uncurry L) (a, b) (w₁, w₂) =
      inner ℝ (DxL L a b) w₁ + inner ℝ (DvL L a b) w₂ := by
  have hD : HasFDerivAt (Function.uncurry L) (fderiv ℝ (Function.uncurry L) (a, b)) (a, b) :=
    (hL.contDiff.differentiable (by norm_num) (a, b)).hasFDerivAt
  have h1 := hD.comp a ((hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const b a))
  have h2 := hD.comp b ((hasFDerivAt_const a b).prodMk (hasFDerivAt_id (𝕜 := ℝ) b))
  have e1 : fderiv ℝ (Function.uncurry L) (a, b) (w₁, 0) = inner ℝ (DxL L a b) w₁ := by
    have hfn : (Function.uncurry L ∘ fun x : Euc n => (id x, b)) = fun x => L x b := rfl
    have : fderiv ℝ (fun x : Euc n => L x b) a w₁ =
        fderiv ℝ (Function.uncurry L) (a, b) (w₁, 0) := by
      rw [← hfn, h1.fderiv]
      rfl
    rw [← this]
    unfold DxL
    rw [inner_gradient_left]
  have e2 : fderiv ℝ (Function.uncurry L) (a, b) (0, w₂) = inner ℝ (DvL L a b) w₂ := by
    have hfn : (Function.uncurry L ∘ Prod.mk a) = L a := rfl
    have : fderiv ℝ (L a) b w₂ = fderiv ℝ (Function.uncurry L) (a, b) (0, w₂) := by
      rw [← hfn, h2.fderiv]
      rfl
    rw [← this]
    unfold DvL
    rw [inner_gradient_left]
  have hsplit : (w₁, w₂) = (w₁, (0 : Euc n)) + ((0 : Euc n), w₂) := by ext <;> simp
  rw [hsplit, map_add, e1, e2]

/-- Uniform second-order Taylor remainder bound for `L` on `ℝⁿ × B̄(0, R₀)`. -/
lemma exists_taylor_bound_L (hL : IsPeriodicTonelli L θ) {R₀ : ℝ} (_hR₀ : 0 ≤ R₀) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ (a b w₁ w₂ : Euc n), ‖b‖ ≤ R₀ → ‖w₂‖ ≤ 1 →
      |L (a + w₁) (b + w₂) - L a b - (inner ℝ (DxL L a b) w₁ + inner ℝ (DvL L a b) w₂)| ≤
        (M₂ / 2) * max ‖w₁‖ ‖w₂‖ ^ 2 := by
  let Df : Euc n × Euc n → (Euc n × Euc n →L[ℝ] ℝ) := fderiv ℝ (Function.uncurry L)
  have hDf_cd : ContDiff ℝ 1 Df := hL.contDiff.fderiv_right (by norm_num)
  have hDf_per : ∀ (k : Fin n → ℤ) (z : Euc n × Euc n), Df (z + (latVec k, 0)) = Df z := by
    intro k z
    have hfun : (fun p : Euc n × Euc n => Function.uncurry L (p + (latVec k, 0))) =
        Function.uncurry L := by
      funext p
      change L (p.1 + latVec k) (p.2 + 0) = L p.1 p.2
      rw [add_zero]
      exact hL.periodic p.2 k p.1
    calc Df (z + (latVec k, 0))
        = fderiv ℝ (fun p => Function.uncurry L (p + (latVec k, 0))) z :=
          (fderiv_comp_add_right (𝕜 := ℝ) (f := Function.uncurry L) (latVec k, 0)).symm
      _ = Df z := by rw [hfun]
  have hD2f_per : ∀ (k : Fin n → ℤ) (y v : Euc n),
      fderiv ℝ Df (y + latVec k, v) = fderiv ℝ Df (y, v) := by
    intro k y v
    have hfun : (fun p : Euc n × Euc n => Df (p + (latVec k, 0))) = Df :=
      funext (hDf_per k)
    have hcomp := fderiv_comp_add_right (𝕜 := ℝ) (f := Df) (latVec k, 0) (x := (y, v))
    rw [hfun] at hcomp
    simpa [Prod.add_def] using hcomp.symm
  obtain ⟨M₂_raw, hM₂⟩ := exists_bound_periodic_prod (hDf_cd.continuous_fderiv one_ne_zero)
    hD2f_per (R₀ + 1)
  let M₂ : ℝ := max M₂_raw 0
  have hM₂_nonneg : 0 ≤ M₂ := le_max_right _ _
  refine ⟨M₂, hM₂_nonneg, fun a b w₁ w₂ hb hw₂ => ?_⟩
  let S : Set (Euc n × Euc n) := Set.univ ×ˢ Metric.closedBall (0 : Euc n) (R₀ + 1)
  have hS_conv : Convex ℝ S := convex_univ.prod (convex_closedBall 0 (R₀ + 1))
  have hS_bound : ∀ z ∈ S, ‖fderiv ℝ Df z‖ ≤ M₂ := by
    rintro ⟨y, v⟩ ⟨_, hv⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    exact (hM₂ y v hv).trans (le_max_left _ _)
  have hDf_diff : ∀ z ∈ S, DifferentiableAt ℝ Df z := fun z _ =>
    (hDf_cd.differentiable one_ne_zero z)
  have h_lip : ∀ p ∈ S, ∀ q ∈ S, ‖Df q - Df p‖ ≤ M₂ * ‖q - p‖ := fun p hp q hq =>
    hS_conv.norm_image_sub_le_of_norm_fderiv_le hDf_diff hS_bound hp hq
  let g : ℝ → ℝ := fun t => L (a + t • w₁) (b + t • w₂)
  let g' : ℝ → ℝ := fun t => Df (a + t • w₁, b + t • w₂) (w₁, w₂)
  have h_hasDeriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hD : HasFDerivAt (Function.uncurry L) (Df (a + t • w₁, b + t • w₂))
        (a + t • w₁, b + t • w₂) :=
      (hL.contDiff.differentiable (by norm_num) _).hasFDerivAt
    have hline1 : HasDerivAt (fun r : ℝ => a + r • w₁) w₁ t := by
      simpa using ((hasDerivAt_id t).smul_const w₁).const_add a
    have hline2 : HasDerivAt (fun r : ℝ => b + r • w₂) w₂ t := by
      simpa using ((hasDerivAt_id t).smul_const w₂).const_add b
    exact hD.comp_hasDerivAt t (hline1.prodMk hline2)
  have hg'_cont : Continuous g' := by
    have hline : Continuous (fun t : ℝ => (a + t • w₁, b + t • w₂)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).prodMk
        (continuous_const.add (continuous_id.smul continuous_const))
    exact ContinuousLinearMap.apply ℝ ℝ (w₁, w₂) |>.continuous.comp
      (hDf_cd.continuous.comp hline)
  have hftc : g 1 - g 0 = ∫ t in (0 : ℝ)..1, g' t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h_hasDeriv t)
      (hg'_cont.intervalIntegrable 0 1)).symm
  have hdiff_eq : g 1 - g 0 - g' 0 = ∫ t in (0 : ℝ)..1, (g' t - g' 0) := by
    rw [hftc, intervalIntegral.integral_sub (hg'_cont.intervalIntegrable 0 1)
      intervalIntegrable_const]
    simp
  have hg0 : g 0 = L a b := by simp [g]
  have hg1 : g 1 = L (a + w₁) (b + w₂) := by simp [g]
  have hg'0 : g' 0 = inner ℝ (DxL L a b) w₁ + inner ℝ (DvL L a b) w₂ := by
    simp [g', Df, fderiv_uncurry_L hL]
  rw [← hg1, ← hg0, ← hg'0, hdiff_eq]
  have hmem0 : (a, b) ∈ S := ⟨trivial, by simpa [dist_zero_right] using by linarith⟩
  have hmem_t : ∀ t ∈ Icc (0 : ℝ) 1, (a + t • w₁, b + t • w₂) ∈ S := by
    intro t ht
    refine ⟨trivial, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖b + t • w₂‖ ≤ ‖b‖ + ‖t • w₂‖ := norm_add_le _ _
      _ = ‖b‖ + |t| * ‖w₂‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖b‖ + t * ‖w₂‖ := by rw [abs_of_nonneg ht.1]
      _ ≤ R₀ + 1 * 1 := add_le_add hb (mul_le_mul ht.2 hw₂ (norm_nonneg _) zero_le_one)
      _ = R₀ + 1 := by ring
  have h_pt_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖g' t - g' 0‖ ≤ M₂ * max ‖w₁‖ ‖w₂‖ ^ 2 * t := by
    intro t ht
    have hD_diff := h_lip (a, b) hmem0 (a + t • w₁, b + t • w₂) (hmem_t t ht)
    have hsub : (a + t • w₁, b + t • w₂) - (a, b) = (t • w₁, t • w₂) := by ext <;> simp
    rw [hsub] at hD_diff
    have hnorm_w : ‖(w₁, w₂)‖ = max ‖w₁‖ ‖w₂‖ := Prod.norm_def (w₁, w₂)
    have hnorm_tw : ‖(t • w₁, t • w₂)‖ = t * max ‖w₁‖ ‖w₂‖ := by
      rw [Prod.norm_def, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
        mul_max_of_nonneg _ _ ht.1]
    calc ‖g' t - g' 0‖
        = ‖(Df (a + t • w₁, b + t • w₂) - Df (a, b)) (w₁, w₂)‖ := by
          simp only [g', zero_smul, add_zero, sub_apply]
      _ ≤ ‖Df (a + t • w₁, b + t • w₂) - Df (a, b)‖ * ‖(w₁, w₂)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M₂ * ‖(t • w₁, t • w₂)‖) * ‖(w₁, w₂)‖ := by gcongr
      _ = M₂ * max ‖w₁‖ ‖w₂‖ ^ 2 * t := by rw [hnorm_tw, hnorm_w]; ring
  calc |∫ t in (0 : ℝ)..1, (g' t - g' 0)|
      ≤ ∫ t in (0 : ℝ)..1, ‖g' t - g' 0‖ := intervalIntegral.abs_integral_le_integral_abs
        zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (M₂ * max ‖w₁‖ ‖w₂‖ ^ 2 * t) :=
        intervalIntegral.integral_mono_on zero_le_one
          ((hg'_cont.sub continuous_const).norm.intervalIntegrable 0 1)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
          h_pt_bound
    _ = (M₂ / 2) * max ‖w₁‖ ‖w₂‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        norm_num
        ring

private lemma sym_taylor_bound_L (_hL : IsPeriodicTonelli L θ) {R₀ M₂ : ℝ}
    (htay : ∀ (a b w₁ w₂ : Euc n), ‖b‖ ≤ R₀ → ‖w₂‖ ≤ 1 →
      |L (a + w₁) (b + w₂) - L a b - (inner ℝ (DxL L a b) w₁ + inner ℝ (DvL L a b) w₂)| ≤
        (M₂ / 2) * max ‖w₁‖ ‖w₂‖ ^ 2)
    {a b w₁ w₂ : Euc n} (hb : ‖b‖ ≤ R₀) (hw₂ : ‖w₂‖ ≤ 1) :
    |L (a + w₁) (b + w₂) + L (a - w₁) (b - w₂) - 2 * L a b| ≤ M₂ * max ‖w₁‖ ‖w₂‖ ^ 2 := by
  have h1 := htay a b w₁ w₂ hb hw₂
  have h2 := htay a b (-w₁) (-w₂) hb (by simpa using hw₂)
  rw [norm_neg, norm_neg, inner_neg_right, inner_neg_right, ← sub_eq_add_neg a w₁,
    ← sub_eq_add_neg b w₂] at h2
  have hsum : L (a + w₁) (b + w₂) + L (a - w₁) (b - w₂) - 2 * L a b =
      (L (a + w₁) (b + w₂) - L a b - (inner ℝ (DxL L a b) w₁ + inner ℝ (DvL L a b) w₂)) +
      (L (a - w₁) (b - w₂) - L a b - (-(inner ℝ (DxL L a b) w₁) + -(inner ℝ (DvL L a b) w₂))) := by
    ring
  rw [hsum]
  calc |(_ : ℝ) + _| ≤ |_| + |_| := abs_add_le _ _
    _ ≤ (M₂ / 2) * max ‖w₁‖ ‖w₂‖ ^ 2 + (M₂ / 2) * max ‖w₁‖ ‖w₂‖ ^ 2 := add_le_add h1 h2
    _ = M₂ * max ‖w₁‖ ‖w₂‖ ^ 2 := by ring

/-- **Theorem 7.15** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: Lipschitz graph thm 1`, `chapter-weakkam.tex`, lines 516–523): there exists `C` depending
only on `L` such that every continuous periodic cell solution `u` satisfies
`|u(x + h) + u(x - h) - 2 u(x)| ≤ C |h|²` for all `x ∈ projectedMatherSet L` and `h ∈ ℝⁿ`. -/
theorem secondDifference_le_projectedMatherSet_aux (hL : IsPeriodicTonelli L θ) :
    ∃ C : ℝ, ∀ (c : ℝ) (u : Euc n → ℝ), Continuous u → IsPeriodic u →
      IsCellSolution (hamOfTonelli L) 0 c u → ∀ x ∈ projectedMatherSet L,
        ∀ h : Euc n, |u (x + h) + u (x - h) - 2 * u x| ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨K, hK⟩ := exists_uniform_lipschitz_cellSolution hL
  obtain ⟨R₀, hR₀_nonneg, hR₀⟩ := exists_speed_bound_matherSet hL
  obtain ⟨M₂, hM₂_nonneg, htay⟩ := exists_taylor_bound_L hL hR₀_nonneg
  let C : ℝ := max (2 * (K : ℝ)) M₂
  refine ⟨C, fun c u hu_cont hu_per hu x hx h => ?_⟩
  have hu_lip : LipschitzWith K u := hK c u hu_cont hu_per hu
  have hu_sub : u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c :=
    ⟨⟨K, hu_lip⟩, hu_per, by simpa only [zero_add] using hu.1⟩
  by_cases hh : 1 ≤ ‖h‖
  · have hplus : |u (x + h) - u x| ≤ (K : ℝ) * ‖h‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hu_lip.dist_le_mul (x + h) x
    have hminus : |u (x - h) - u x| ≤ (K : ℝ) * ‖h‖ := by
      simpa [Real.dist_eq, dist_eq_norm, norm_neg] using hu_lip.dist_le_mul (x - h) x
    have hsq : ‖h‖ ≤ ‖h‖ ^ 2 := by nlinarith
    calc |u (x + h) + u (x - h) - 2 * u x|
        = |(u (x + h) - u x) + (u (x - h) - u x)| := by ring_nf
      _ ≤ |u (x + h) - u x| + |u (x - h) - u x| := abs_add_le _ _
      _ ≤ (K : ℝ) * ‖h‖ + (K : ℝ) * ‖h‖ := add_le_add hplus hminus
      _ = (2 * (K : ℝ)) * ‖h‖ := by ring
      _ ≤ (2 * (K : ℝ)) * ‖h‖ ^ 2 := by gcongr
      _ ≤ C * ‖h‖ ^ 2 := by gcongr; exact le_max_left _ _
  · have hh_lt : ‖h‖ < 1 := not_le.1 hh
    have hh_le : ‖h‖ ≤ 1 := hh_lt.le
    obtain ⟨⟨x', v⟩, hzv, hxx'⟩ := hx
    dsimp only at hxx'
    rw [hxx'] at hzv
    let z : Euc n × Euc n := (x, v)
    obtain ⟨γ, ⟨hγ, hγ0, hγd0⟩, -⟩ := existsUnique_eulerLagrangeCurve hL z
    have hflow_eq : ∀ s, eulerLagrangeFlow L s z = (γ s, deriv γ s) :=
      eulerLagrangeFlow_eq hL hγ hγ0 hγd0
    have hspeed : ∀ s : ℝ, ‖deriv γ s‖ ≤ R₀ := fun s => by
      have hs := hR₀ z hzv s
      rwa [hflow_eq s] at hs
    -- Lower bound via `[0, 1]` and `γ(s) ± (1 - s) h`
    have h_low : -(M₂ * ‖h‖ ^ 2) ≤ u (x + h) + u (x - h) - 2 * u x := by
      let γp : ℝ → Euc n := fun s => γ s + (1 - s) • h
      let γm : ℝ → Euc n := fun s => γ s - (1 - s) • h
      have hlin : ContDiff ℝ 1 (fun s : ℝ => (1 - s) • h) :=
        (contDiff_const.sub contDiff_id).smul contDiff_const
      have hγp_cd : ContDiffOn ℝ 1 γp (Icc 0 1) := (hγ.1.add hlin).contDiffOn
      have hγm_cd : ContDiffOn ℝ 1 γm (Icc 0 1) := (hγ.1.sub hlin).contDiffOn
      have hact_p := action_inequality_Icc hL hu_sub zero_le_one hγp_cd
      have hact_m := action_inequality_Icc hL hu_sub zero_le_one hγm_cd
      have hcal := isCalibrated_matherSet_aux hL hu_cont hu_per hu hzv zero_le_one
      have hp0 : γp 0 = x + h := by simp [γp, hγ0, z]
      have hp1 : γp 1 = γ 1 := by simp [γp]
      have hm0 : γm 0 = x - h := by simp [γm, hγ0, z]
      have hm1 : γm 1 = γ 1 := by simp [γm]
      have hcal_eq : u (γ 1) - u x = ∫ s in (0 : ℝ)..1, (L (γ s) (deriv γ s) + c) := by
        simpa [hflow_eq, hγ0, z] using hcal
      have hd_p : ∀ s ∈ uIcc (0 : ℝ) 1, derivWithin γp (Icc 0 1) s = deriv γ s - h := by
        intro s hs
        have hd_lin : HasDerivAt (fun r : ℝ => (1 - r) • h) (-h) s := by
          have := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const h
          simpa [neg_one_smul] using this.congr_deriv (by simp : (0 - 1 : ℝ) • h = -h)
        have hd_tot : HasDerivAt γp (deriv γ s + -h) s :=
          (hγ.1.differentiable one_ne_zero s).hasDerivAt.add hd_lin
        have hdw := hd_tot.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc zero_lt_one _ (by simpa [uIcc_of_le zero_le_one] using hs))
        rwa [← sub_eq_add_neg] at hdw
      have hd_m : ∀ s ∈ uIcc (0 : ℝ) 1, derivWithin γm (Icc 0 1) s = deriv γ s + h := by
        intro s hs
        have hd_lin : HasDerivAt (fun r : ℝ => (1 - r) • h) (-h) s := by
          have := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const h
          simpa [neg_one_smul] using this.congr_deriv (by simp : (0 - 1 : ℝ) • h = -h)
        have hd_tot : HasDerivAt γm (deriv γ s - -h) s :=
          (hγ.1.differentiable one_ne_zero s).hasDerivAt.sub hd_lin
        have hdw := hd_tot.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc zero_lt_one _ (by simpa [uIcc_of_le zero_le_one] using hs))
        rwa [sub_neg_eq_add] at hdw
      have hIp : (∫ s in (0 : ℝ)..1, (L (γp s) (derivWithin γp (Icc 0 1) s) + c)) =
          ∫ s in (0 : ℝ)..1, (L (γ s + (1 - s) • h) (deriv γ s - h) + c) :=
        intervalIntegral.integral_congr fun s hs => by rw [hd_p s hs]
      have hIm : (∫ s in (0 : ℝ)..1, (L (γm s) (derivWithin γm (Icc 0 1) s) + c)) =
          ∫ s in (0 : ℝ)..1, (L (γ s - (1 - s) • h) (deriv γ s + h) + c) :=
        intervalIntegral.integral_congr fun s hs => by rw [hd_m s hs]
      rw [hp1, hp0, hIp] at hact_p
      rw [hm1, hm0, hIm] at hact_m
      have hint1 : IntervalIntegrable
          (fun s => L (γ s + (1 - s) • h) (deriv γ s - h) + c) volume 0 1 :=
        ((hL.contDiff.continuous.comp ((hγ.1.continuous.add hlin.continuous).prodMk
          ((hγ.1.continuous_deriv le_rfl).sub continuous_const))).add
            continuous_const).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable
          (fun s => L (γ s - (1 - s) • h) (deriv γ s + h) + c) volume 0 1 :=
        ((hL.contDiff.continuous.comp ((hγ.1.continuous.sub hlin.continuous).prodMk
          ((hγ.1.continuous_deriv le_rfl).add continuous_const))).add
            continuous_const).intervalIntegrable 0 1
      have hint0 : IntervalIntegrable (fun s => L (γ s) (deriv γ s) + c) volume 0 1 :=
        ((hL.contDiff.continuous.comp (hγ.1.continuous.prodMk
          (hγ.1.continuous_deriv le_rfl))).add continuous_const).intervalIntegrable 0 1
      have hdiff_int : -(M₂ * ‖h‖ ^ 2) ≤
          ∫ s in (0 : ℝ)..1, (2 * L (γ s) (deriv γ s) -
            L (γ s + (1 - s) • h) (deriv γ s - h) -
            L (γ s - (1 - s) • h) (deriv γ s + h)) := by
        have h_pt : ∀ s ∈ Icc (0 : ℝ) 1,
            -(M₂ * ‖h‖ ^ 2) ≤ 2 * L (γ s) (deriv γ s) -
              L (γ s + (1 - s) • h) (deriv γ s - h) -
              L (γ s - (1 - s) • h) (deriv γ s + h) := by
          intro s hs
          have hsym := sym_taylor_bound_L hL htay (a := γ s) (b := deriv γ s)
            (w₁ := (1 - s) • h) (w₂ := -h) (hspeed s) (by simpa using hh_le)
          have hmax : max ‖(1 - s) • h‖ ‖-h‖ = ‖h‖ := by
            rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
            exact max_eq_right (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1]))
          rw [hmax, sub_neg_eq_add, ← sub_eq_add_neg (deriv γ s) h] at hsym
          have := (abs_le.1 hsym).2
          linarith
        have hmono := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
          ((hint0.const_mul 2).sub hint1 |>.sub hint2 |>.congr fun s _ => by ring) h_pt
        simpa [intervalIntegral.integral_const] using hmono
      have hid_int : (∫ s in (0 : ℝ)..1, (2 * L (γ s) (deriv γ s) -
          L (γ s + (1 - s) • h) (deriv γ s - h) -
          L (γ s - (1 - s) • h) (deriv γ s + h))) =
          2 * (∫ s in (0 : ℝ)..1, (L (γ s) (deriv γ s) + c)) -
          (∫ s in (0 : ℝ)..1, (L (γ s + (1 - s) • h) (deriv γ s - h) + c)) -
          (∫ s in (0 : ℝ)..1, (L (γ s - (1 - s) • h) (deriv γ s + h) + c)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
          (hint0.const_mul 2) hint1, ← intervalIntegral.integral_sub
          ((hint0.const_mul 2).sub hint1) hint2]
        refine intervalIntegral.integral_congr fun s _ => by ring
      rw [hid_int, ← hcal_eq] at hdiff_int
      linarith
    -- Upper bound via `[-1, 0]` and `γ(s) ± (1 + s) h` (corrected misprint row 76)
    have h_up : u (x + h) + u (x - h) - 2 * u x ≤ M₂ * ‖h‖ ^ 2 := by
      let γp : ℝ → Euc n := fun s => γ s + (1 + s) • h
      let γm : ℝ → Euc n := fun s => γ s - (1 + s) • h
      have hlin : ContDiff ℝ 1 (fun s : ℝ => (1 + s) • h) :=
        (contDiff_const.add contDiff_id).smul contDiff_const
      have hγp_cd : ContDiffOn ℝ 1 γp (Icc (-1) 0) := (hγ.1.add hlin).contDiffOn
      have hγm_cd : ContDiffOn ℝ 1 γm (Icc (-1) 0) := (hγ.1.sub hlin).contDiffOn
      have hact_p := action_inequality_Icc hL hu_sub (by norm_num : (-1 : ℝ) ≤ 0) hγp_cd
      have hact_m := action_inequality_Icc hL hu_sub (by norm_num : (-1 : ℝ) ≤ 0) hγm_cd
      have hcal := isCalibrated_matherSet_aux hL hu_cont hu_per hu hzv
        (by norm_num : (-1 : ℝ) ≤ 0)
      have hp0 : γp 0 = x + h := by simp [γp, hγ0, z]
      have hp1 : γp (-1) = γ (-1) := by simp [γp]
      have hm0 : γm 0 = x - h := by simp [γm, hγ0, z]
      have hm1 : γm (-1) = γ (-1) := by simp [γm]
      have hcal_eq : u x - u (γ (-1)) = ∫ s in (-1 : ℝ)..0, (L (γ s) (deriv γ s) + c) := by
        simpa [hflow_eq, hγ0, z] using hcal
      have hd_p : ∀ s ∈ uIcc (-1 : ℝ) 0, derivWithin γp (Icc (-1) 0) s = deriv γ s + h := by
        intro s hs
        have hd_lin : HasDerivAt (fun r : ℝ => (1 + r) • h) h s := by
          have := ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).smul_const h
          simpa using this.congr_deriv (by simp : (0 + 1 : ℝ) • h = h)
        have hd_tot : HasDerivAt γp (deriv γ s + h) s :=
          (hγ.1.differentiable one_ne_zero s).hasDerivAt.add hd_lin
        exact hd_tot.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) _
            (by simpa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] using hs))
      have hd_m : ∀ s ∈ uIcc (-1 : ℝ) 0, derivWithin γm (Icc (-1) 0) s = deriv γ s - h := by
        intro s hs
        have hd_lin : HasDerivAt (fun r : ℝ => (1 + r) • h) h s := by
          have := ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).smul_const h
          simpa using this.congr_deriv (by simp : (0 + 1 : ℝ) • h = h)
        have hd_tot : HasDerivAt γm (deriv γ s - h) s :=
          (hγ.1.differentiable one_ne_zero s).hasDerivAt.sub hd_lin
        exact hd_tot.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) _
            (by simpa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] using hs))
      have hIp : (∫ s in (-1 : ℝ)..0, (L (γp s) (derivWithin γp (Icc (-1) 0) s) + c)) =
          ∫ s in (-1 : ℝ)..0, (L (γ s + (1 + s) • h) (deriv γ s + h) + c) :=
        intervalIntegral.integral_congr fun s hs => by rw [hd_p s hs]
      have hIm : (∫ s in (-1 : ℝ)..0, (L (γm s) (derivWithin γm (Icc (-1) 0) s) + c)) =
          ∫ s in (-1 : ℝ)..0, (L (γ s - (1 + s) • h) (deriv γ s - h) + c) :=
        intervalIntegral.integral_congr fun s hs => by rw [hd_m s hs]
      rw [hp0, hp1, hIp] at hact_p
      rw [hm0, hm1, hIm] at hact_m
      have hint1 : IntervalIntegrable
          (fun s => L (γ s + (1 + s) • h) (deriv γ s + h) + c) volume (-1) 0 :=
        ((hL.contDiff.continuous.comp ((hγ.1.continuous.add hlin.continuous).prodMk
          ((hγ.1.continuous_deriv le_rfl).add continuous_const))).add
            continuous_const).intervalIntegrable (-1) 0
      have hint2 : IntervalIntegrable
          (fun s => L (γ s - (1 + s) • h) (deriv γ s - h) + c) volume (-1) 0 :=
        ((hL.contDiff.continuous.comp ((hγ.1.continuous.sub hlin.continuous).prodMk
          ((hγ.1.continuous_deriv le_rfl).sub continuous_const))).add
            continuous_const).intervalIntegrable (-1) 0
      have hint0 : IntervalIntegrable (fun s => L (γ s) (deriv γ s) + c) volume (-1) 0 :=
        ((hL.contDiff.continuous.comp (hγ.1.continuous.prodMk
          (hγ.1.continuous_deriv le_rfl))).add continuous_const).intervalIntegrable (-1) 0
      have hdiff_int : ∫ s in (-1 : ℝ)..0, (L (γ s + (1 + s) • h) (deriv γ s + h) +
            L (γ s - (1 + s) • h) (deriv γ s - h) - 2 * L (γ s) (deriv γ s)) ≤
          M₂ * ‖h‖ ^ 2 := by
        have h_pt : ∀ s ∈ Icc (-1 : ℝ) 0,
            L (γ s + (1 + s) • h) (deriv γ s + h) +
              L (γ s - (1 + s) • h) (deriv γ s - h) - 2 * L (γ s) (deriv γ s) ≤
            M₂ * ‖h‖ ^ 2 := by
          intro s hs
          have hsym := sym_taylor_bound_L hL htay (a := γ s) (b := deriv γ s)
            (w₁ := (1 + s) • h) (w₂ := h) (hspeed s) hh_le
          have hmax : max ‖(1 + s) • h‖ ‖h‖ = ‖h‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.1])]
            exact max_eq_right (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.2]))
          rw [hmax] at hsym
          exact (abs_le.1 hsym).2
        have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 0)
          ((hint1.add hint2).sub (hint0.const_mul 2) |>.congr fun s _ => by ring)
          intervalIntegrable_const h_pt
        simpa [intervalIntegral.integral_const] using hmono
      have hid_int : (∫ s in (-1 : ℝ)..0, (L (γ s + (1 + s) • h) (deriv γ s + h) +
          L (γ s - (1 + s) • h) (deriv γ s - h) - 2 * L (γ s) (deriv γ s))) =
          (∫ s in (-1 : ℝ)..0, (L (γ s + (1 + s) • h) (deriv γ s + h) + c)) +
          (∫ s in (-1 : ℝ)..0, (L (γ s - (1 + s) • h) (deriv γ s - h) + c)) -
          2 * (∫ s in (-1 : ℝ)..0, (L (γ s) (deriv γ s) + c)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint1 hint2,
          ← intervalIntegral.integral_sub (hint1.add hint2) (hint0.const_mul 2)]
        refine intervalIntegral.integral_congr fun s _ => by ring
      rw [hid_int, ← hcal_eq] at hdiff_int
      linarith
    exact (abs_le.2 ⟨h_low, h_up⟩).trans (by gcongr; exact le_max_right _ _)

end PDEBase.Control

end
