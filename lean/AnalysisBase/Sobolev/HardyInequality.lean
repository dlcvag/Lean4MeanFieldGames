/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Hardy's Inequality in `ℝⁿ` (`n ≥ 3`)

This file formalizes Hardy's inequality in dimension `n ≥ 3`, following Evans, *Partial
Differential Equations*, second edition (2010), Section 5.8.4, Theorem 7 (printed p. 296):

* `AnalysisBase.Sobolev.hardy_inequality_compactSupport`: the sharp whole-space Hardy inequality
  for `C¹` compactly supported functions on `ℝⁿ` (`n ≥ 3`):
  `∫ u(x)² / ‖x‖² dx ≤ (2 / (n - 2))² ∫ ‖Du(x)‖² dx`,
  together with integrability of `u² / ‖x‖²`.
* `AnalysisBase.Sobolev.hardy_inequality_closedBall`: Evans Section 5.8 Theorem 7 (p. 296) on a
  closed ball `B(0, r)` for functions that are `C¹` on `B(0, r)`:
  `∫_{B(0, r)} u(x)² / ‖x‖² dx ≤ C(n) ∫_{B(0, r)} (‖Du(x)‖² + u(x)² / r²) dx`,
  together with integrability of `u² / ‖x‖²` on `B(0, r)`.

The whole-space proof regularizes `‖x‖²` to `‖x‖² + ε²` (`ε > 0`), applies Mathlib's integration
by parts (`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) to `u²` and the smooth vector
field `x / (‖x‖² + ε²)`, uses AM–GM, and passes to the limit `ε → 0⁺` via monotone convergence.
The ball estimate follows by multiplying by a rescaled `ContDiffBump` cutoff function.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace AnalysisBase.Sobolev

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma hasFDerivAt_norm_sq_euc {n : ℕ} (x : E n) :
    HasFDerivAt (fun y : E n => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have h : (fun y : E n => ‖y‖ ^ 2) = fun y => ⟪y, y⟫ :=
    funext fun y => (real_inner_self_eq_norm_sq y).symm
  rw [h]
  have hd := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  have heq : fderivInnerCLM ℝ (id x, id x) ∘SL
      (ContinuousLinearMap.id ℝ (E n)).prod (ContinuousLinearMap.id ℝ (E n)) =
      (2 : ℝ) • innerSL ℝ x := by
    ext v
    simp [fderivInnerCLM_apply, real_inner_comm, two_mul]
  rwa [heq] at hd

private lemma hardy_regularized {n : ℕ} (hn : 3 ≤ n) {u : E n → ℝ}
    (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, u x ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤
      (2 / ((n : ℝ) - 2)) ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  let d : E n → ℝ := fun x => ‖x‖ ^ 2 + ε ^ 2
  have hd_pos : ∀ x : E n, 0 < d x := fun x => by
    dsimp only [d]; positivity
  have hd_cont : Continuous d := (continuous_norm.pow 2).add continuous_const
  let e : Fin n → E n := fun i => EuclideanSpace.single i (1 : ℝ)
  let g : Fin n → E n → ℝ := fun i x => x i / d x
  have hu_diff : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hu_cont : Continuous u := hu.continuous
  have hdu_cont : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hu2_diff : Differentiable ℝ (fun x => u x ^ 2) := hu_diff.pow 2
  have hu2_supp : HasCompactSupport (fun x => u x ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hsupp fun x hx =>
      subset_tsupport u (by simpa [Function.mem_support] using hx)
  have hd_hasFDeriv : ∀ x : E n, HasFDerivAt d ((2 : ℝ) • innerSL ℝ x) x := fun x =>
    (hasFDerivAt_norm_sq_euc x).add_const (ε ^ 2)
  have hg_hasFDeriv : ∀ i : Fin n, ∀ x : E n,
      HasFDerivAt (g i)
        ((d x ^ 2)⁻¹ • (d x • (EuclideanSpace.proj i : E n →L[ℝ] ℝ) -
          x i • ((2 : ℝ) • innerSL ℝ x))) x := fun i x => by
    have hp : HasFDerivAt (fun y : E n => y i) (EuclideanSpace.proj i : E n →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : E n →L[ℝ] ℝ).hasFDerivAt
    have hinv : HasFDerivAt (fun y : E n => (d y)⁻¹)
        ((-(d x ^ 2)⁻¹) • ((2 : ℝ) • innerSL ℝ x)) x := by
      have h1 := (hasDerivAt_inv (hd_pos x).ne').comp_hasFDerivAt x (hd_hasFDeriv x)
      convert h1 using 1
      ext v
      simp
    have hmul := hp.mul hinv
    have hgeq : g i = fun y : E n => y i * (d y)⁻¹ := funext fun y => div_eq_mul_inv _ _
    rw [hgeq]
    convert hmul using 1
    ext v
    have hdne : d x ≠ 0 := (hd_pos x).ne'
    simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]
    field_simp [hdne]
    ring
  have hg_diff : ∀ i : Fin n, Differentiable ℝ (g i) :=
    fun i x => (hg_hasFDeriv i x).differentiableAt
  have hg_cont : ∀ i : Fin n, Continuous (g i) :=
    fun i => (EuclideanSpace.proj i).continuous.div hd_cont fun x => (hd_pos x).ne'
  have hg_fderiv_eval : ∀ i : Fin n, ∀ x : E n,
      fderiv ℝ (g i) x (e i) = 1 / d x - 2 * (x i) ^ 2 / (d x) ^ 2 := fun i x => by
    rw [(hg_hasFDeriv i x).fderiv]
    have hproj : (EuclideanSpace.proj i : E n →L[ℝ] ℝ) (e i) = 1 := by
      simp [e]
    have hinner : innerSL ℝ x (e i) = x i := by
      simp [e, EuclideanSpace.inner_single_right]
    simp only [smul_apply, sub_apply, smul_eq_mul, hproj, hinner]
    have hdne : d x ≠ 0 := (hd_pos x).ne'
    field_simp [hdne]
  have hu2_fderiv_eval : ∀ i : Fin n, ∀ x : E n,
      fderiv ℝ (fun y => u y ^ 2) x (e i) = 2 * u x * fderiv ℝ u x (e i) := fun i x => by
    have h := ((hu_diff x).hasFDerivAt.pow 2).fderiv
    rw [h]
    simp [mul_assoc]
  -- Apply integration by parts in each coordinate direction `e i`
  have hibp : ∀ i : Fin n,
      ∫ x, u x ^ 2 * fderiv ℝ (g i) x (e i) =
        -∫ x, fderiv ℝ (fun y => u y ^ 2) x (e i) * g i x := fun i => by
    have h1 : Integrable (fun x => fderiv ℝ (fun y => u y ^ 2) x (e i) * g i x) volume := by
      have hcont : Continuous (fun x => fderiv ℝ (fun y => u y ^ 2) x (e i) * g i x) := by
        simp_rw [hu2_fderiv_eval]
        exact ((continuous_const.mul hu_cont).mul
          (hdu_cont.clm_apply continuous_const)).mul (hg_cont i)
      have hcs : HasCompactSupport (fun x => fderiv ℝ (fun y => u y ^ 2) x (e i) * g i x) := by
        simp_rw [hu2_fderiv_eval]
        refine ((hsupp.mul_left).mul_right).mul_right
      exact hcont.integrable_of_hasCompactSupport hcs
    have h2 : Integrable (fun x => u x ^ 2 * fderiv ℝ (g i) x (e i)) volume := by
      have hcont : Continuous (fun x => u x ^ 2 * fderiv ℝ (g i) x (e i)) := by
        simp_rw [hg_fderiv_eval]
        exact (hu_cont.pow 2).mul
          ((continuous_const.div hd_cont fun x => (hd_pos x).ne').sub
            ((continuous_const.mul ((EuclideanSpace.proj i).continuous.pow 2)).div
              (hd_cont.pow 2) fun x => pow_ne_zero 2 (hd_pos x).ne'))
      exact hcont.integrable_of_hasCompactSupport hu2_supp.mul_right
    have h3 : Integrable (fun x => u x ^ 2 * g i x) volume :=
      ((hu_cont.pow 2).mul (hg_cont i)).integrable_of_hasCompactSupport hu2_supp.mul_right
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
      (fun x _ => hu2_diff x) (fun x _ => hg_diff i x)
  -- Sum over `i : Fin n`
  have hsum_ibp :
      ∫ x, u x ^ 2 * (∑ i : Fin n, fderiv ℝ (g i) x (e i)) =
        -∫ x, ∑ i : Fin n, fderiv ℝ (fun y => u y ^ 2) x (e i) * g i x := by
    have hL : (∑ i : Fin n, ∫ x, u x ^ 2 * fderiv ℝ (g i) x (e i)) =
        ∫ x, u x ^ 2 * (∑ i : Fin n, fderiv ℝ (g i) x (e i)) := by
      rw [← integral_finsetSum]
      · refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [Finset.mul_sum]
      · intro i _
        have hcont : Continuous (fun x => u x ^ 2 * fderiv ℝ (g i) x (e i)) := by
          simp_rw [hg_fderiv_eval]
          exact (hu_cont.pow 2).mul
            ((continuous_const.div hd_cont fun x => (hd_pos x).ne').sub
              ((continuous_const.mul ((EuclideanSpace.proj i).continuous.pow 2)).div
                (hd_cont.pow 2) fun x => pow_ne_zero 2 (hd_pos x).ne'))
        exact hcont.integrable_of_hasCompactSupport hu2_supp.mul_right
    have hR : (∑ i : Fin n, ∫ x, fderiv ℝ (fun y => u y ^ 2) x (e i) * g i x) =
        ∫ x, ∑ i : Fin n, fderiv ℝ (fun y => u y ^ 2) x (e i) * g i x := by
      rw [← integral_finsetSum]
      intro i _
      have hcont : Continuous (fun x => fderiv ℝ (fun y => u y ^ 2) x (e i) * g i x) := by
        simp_rw [hu2_fderiv_eval]
        exact ((continuous_const.mul hu_cont).mul
          (hdu_cont.clm_apply continuous_const)).mul (hg_cont i)
      have hcs : HasCompactSupport (fun x => fderiv ℝ (fun y => u y ^ 2) x (e i) * g i x) := by
        simp_rw [hu2_fderiv_eval]
        exact ((hsupp.mul_left).mul_right).mul_right
      exact hcont.integrable_of_hasCompactSupport hcs
    rw [← hL, ← hR, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hibp i
  -- Pointwise lower bound on the divergence: ∑ i, ∂_i g_i(x) ≥ (n - 2) / d(x)
  have hdiv_ge : ∀ x : E n, ((n : ℝ) - 2) / d x ≤ ∑ i : Fin n, fderiv ℝ (g i) x (e i) :=
    fun x => by
    simp_rw [hg_fderiv_eval]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_div, ← Finset.mul_sum]
    have hnorm_sq : (∑ i : Fin n, (x i) ^ 2) = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq]
    have hd_p : 0 < d x := hd_pos x
    rw [div_le_iff₀ hd_p]
    have hcalc : ((n : ℝ) * (1 / d x) - 2 * ‖x‖ ^ 2 / d x ^ 2) * d x =
        ((n : ℝ) * d x - 2 * ‖x‖ ^ 2) / d x := by
      field_simp [hd_p.ne']
    rw [hcalc, le_div_iff₀ hd_p]
    dsimp only [d]
    nlinarith [sq_nonneg ε]
  -- Pointwise identity for the RHS sum: ∑ i, ∂_i(u²) g_i = (2 u / d) * fderiv u x x
  have hrhs_eq : ∀ x : E n,
      (∑ i : Fin n, fderiv ℝ (fun y => u y ^ 2) x (e i) * g i x) =
        (2 * u x / d x) * fderiv ℝ u x x := fun x => by
    simp_rw [hu2_fderiv_eval, g]
    have hlin : (∑ i : Fin n, 2 * u x * fderiv ℝ u x (e i) * (x i / d x)) =
        (2 * u x / d x) * ∑ i : Fin n, x i * fderiv ℝ u x (e i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hlin]
    congr 1
    have hrepr : (∑ i : Fin n, x i • e i) = x := by
      ext j
      simp [e, Pi.single_apply]
    have heval : fderiv ℝ u x x = fderiv ℝ u x (∑ i : Fin n, x i • e i) :=
      congrArg (fderiv ℝ u x) hrepr.symm
    rw [heval, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  -- Pointwise upper bound on the negated RHS by Young's inequality
  have hrhs_le : ∀ x : E n,
      -((2 * u x / d x) * fderiv ℝ u x x) ≤
        ((n : ℝ) - 2) / 2 * (u x ^ 2 / d x) + (2 / ((n : ℝ) - 2)) * ‖fderiv ℝ u x‖ ^ 2 :=
    fun x => by
    have hd_p : 0 < d x := hd_pos x
    have hsqrt_pos : 0 < Real.sqrt (d x) := Real.sqrt_pos.mpr hd_p
    have hnorm_le : ‖x‖ ≤ Real.sqrt (d x) := by
      rw [← Real.sqrt_sq (norm_nonneg x)]
      exact Real.sqrt_le_sqrt (by dsimp only [d]; linarith [sq_nonneg ε])
    have habs : -((2 * u x / d x) * fderiv ℝ u x x) ≤
        2 * |u x| * ‖fderiv ℝ u x‖ * ‖x‖ / d x := by
      have h1 : -((2 * u x / d x) * fderiv ℝ u x x) ≤ |((2 * u x / d x) * fderiv ℝ u x x)| :=
        neg_le_abs _
      have h2 : |((2 * u x / d x) * fderiv ℝ u x x)| =
          2 * |u x| * |fderiv ℝ u x x| / d x := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos hd_p]
        ring
      have h3 : |fderiv ℝ u x x| ≤ ‖fderiv ℝ u x‖ * ‖x‖ := by
        simpa [Real.norm_eq_abs] using (fderiv ℝ u x).le_opNorm x
      calc -((2 * u x / d x) * fderiv ℝ u x x)
          ≤ 2 * |u x| * |fderiv ℝ u x x| / d x := h2 ▸ h1
        _ ≤ 2 * |u x| * (‖fderiv ℝ u x‖ * ‖x‖) / d x := by
            gcongr
        _ = 2 * |u x| * ‖fderiv ℝ u x‖ * ‖x‖ / d x := by ring
    have h4 : 2 * |u x| * ‖fderiv ℝ u x‖ * ‖x‖ / d x ≤
        2 * |u x| * ‖fderiv ℝ u x‖ * Real.sqrt (d x) / d x := by
      gcongr
    have h5 : 2 * |u x| * ‖fderiv ℝ u x‖ * Real.sqrt (d x) / d x ≤
        ((n : ℝ) - 2) / 2 * (u x ^ 2 / d x) + (2 / ((n : ℝ) - 2)) * ‖fderiv ℝ u x‖ ^ 2 := by
      have hsq : 0 ≤ (((n : ℝ) - 2) * |u x| - 2 * Real.sqrt (d x) * ‖fderiv ℝ u x‖) ^ 2 :=
        sq_nonneg _
      have hsq_u : |u x| ^ 2 = u x ^ 2 := sq_abs (u x)
      have hsq_d : Real.sqrt (d x) ^ 2 = d x := Real.sq_sqrt hd_p.le
      have hdenom : 0 < 2 * ((n : ℝ) - 2) * d x := by positivity
      rw [← sub_nonneg]
      have hrew : ((n : ℝ) - 2) / 2 * (u x ^ 2 / d x) +
          2 / ((n : ℝ) - 2) * ‖fderiv ℝ u x‖ ^ 2 -
          2 * |u x| * ‖fderiv ℝ u x‖ * Real.sqrt (d x) / d x =
          (((n : ℝ) - 2) * |u x| - 2 * Real.sqrt (d x) * ‖fderiv ℝ u x‖) ^ 2 /
            (2 * ((n : ℝ) - 2) * d x) := by
        field_simp [hd_p.ne', hn2_pos.ne']
        nlinarith [hsq_u, hsq_d]
      rw [hrew]
      exact div_nonneg hsq hdenom.le
    exact habs.trans (h4.trans h5)
  -- Integrability of the two main terms
  have hint_u2d : Integrable (fun x => u x ^ 2 / d x) volume := by
    have hcs : HasCompactSupport (fun x => u x ^ 2 / d x) :=
      HasCompactSupport.of_support_subset_isCompact hu2_supp fun x hx => by
        simp only [Function.mem_support, ne_eq, div_eq_zero_iff, not_or] at hx
        exact subset_tsupport _ hx.1
    exact ((hu_cont.pow 2).div hd_cont fun x => (hd_pos x).ne').integrable_of_hasCompactSupport hcs
  have hint_du2 : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) volume := by
    have hcont : Continuous (fun x => ‖fderiv ℝ u x‖ ^ 2) := (hdu_cont.norm).pow 2
    have hcs : HasCompactSupport (fun x => ‖fderiv ℝ u x‖ ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (hsupp.fderiv ℝ) fun x hx => by
        simp only [Function.mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero] at hx
        exact subset_tsupport _ hx
    exact hcont.integrable_of_hasCompactSupport hcs
  have hint_div : Integrable (fun x => u x ^ 2 * ∑ i : Fin n, fderiv ℝ (g i) x (e i)) volume := by
    have hcont : Continuous (fun x => u x ^ 2 * ∑ i : Fin n, fderiv ℝ (g i) x (e i)) := by
      simp_rw [hg_fderiv_eval]
      refine (hu_cont.pow 2).mul (continuous_finsetSum _ fun i _ => ?_)
      exact (continuous_const.div hd_cont fun x => (hd_pos x).ne').sub
        ((continuous_const.mul ((EuclideanSpace.proj i).continuous.pow 2)).div
          (hd_cont.pow 2) fun x => pow_ne_zero 2 (hd_pos x).ne')
    exact hcont.integrable_of_hasCompactSupport hu2_supp.mul_right
  have hint_rhs : Integrable (fun x => -((2 * u x / d x) * fderiv ℝ u x x)) volume := by
    have hcont : Continuous (fun x => -((2 * u x / d x) * fderiv ℝ u x x)) :=
      (((continuous_const.mul hu_cont).div hd_cont fun x => (hd_pos x).ne').mul
        (hdu_cont.clm_apply continuous_id)).neg
    have hcs : HasCompactSupport (fun x => -((2 * u x / d x) * fderiv ℝ u x x)) :=
      HasCompactSupport.of_support_subset_isCompact hsupp fun x hx => by
        simp only [Function.mem_support, ne_eq, neg_eq_zero, mul_eq_zero, div_eq_zero_iff,
          not_or] at hx
        exact subset_tsupport _ hx.1.1.2
    exact hcont.integrable_of_hasCompactSupport hcs
  -- Combine integral inequalities
  have h1 : ((n : ℝ) - 2) * ∫ x, u x ^ 2 / d x ≤
      ∫ x, u x ^ 2 * ∑ i : Fin n, fderiv ℝ (g i) x (e i) := by
    rw [← integral_const_mul]
    refine integral_mono (hint_u2d.const_mul _) hint_div fun x => ?_
    have hm := mul_le_mul_of_nonneg_left (hdiv_ge x) (sq_nonneg (u x))
    have heq : ((n : ℝ) - 2) * (u x ^ 2 / d x) = u x ^ 2 * (((n : ℝ) - 2) / d x) := by ring
    linarith
  have h2 : ∫ x, u x ^ 2 * ∑ i : Fin n, fderiv ℝ (g i) x (e i) =
      ∫ x, -((2 * u x / d x) * fderiv ℝ u x x) := by
    rw [hsum_ibp, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [hrhs_eq]
  have h3 : (∫ x, -((2 * u x / d x) * fderiv ℝ u x x)) ≤
      ((n : ℝ) - 2) / 2 * (∫ x, u x ^ 2 / d x) +
        (2 / ((n : ℝ) - 2)) * (∫ x, ‖fderiv ℝ u x‖ ^ 2) := by
    calc (∫ x, -((2 * u x / d x) * fderiv ℝ u x x))
        ≤ ∫ x, (((n : ℝ) - 2) / 2 * (u x ^ 2 / d x) +
            (2 / ((n : ℝ) - 2)) * ‖fderiv ℝ u x‖ ^ 2) :=
          integral_mono hint_rhs ((hint_u2d.const_mul _).add (hint_du2.const_mul _)) hrhs_le
      _ = ((n : ℝ) - 2) / 2 * (∫ x, u x ^ 2 / d x) +
            (2 / ((n : ℝ) - 2)) * (∫ x, ‖fderiv ℝ u x‖ ^ 2) := by
          rw [integral_add (hint_u2d.const_mul _) (hint_du2.const_mul _),
            integral_const_mul, integral_const_mul]
  have h4 : ((n : ℝ) - 2) / 2 * (∫ x, u x ^ 2 / d x) ≤
      (2 / ((n : ℝ) - 2)) * (∫ x, ‖fderiv ℝ u x‖ ^ 2) := by
    have hsplit : ((n : ℝ) - 2) * (∫ x, u x ^ 2 / d x) =
        ((n : ℝ) - 2) / 2 * (∫ x, u x ^ 2 / d x) +
          ((n : ℝ) - 2) / 2 * (∫ x, u x ^ 2 / d x) := by
      ring
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn2_pos.le)
  have h6 : 2 / ((n : ℝ) - 2) * (((n : ℝ) - 2) / 2 * ∫ x, u x ^ 2 / d x) =
      ∫ x, u x ^ 2 / d x := by
    field_simp [hn2_pos.ne']
  have h7 : 2 / ((n : ℝ) - 2) * (2 / ((n : ℝ) - 2) * ∫ x, ‖fderiv ℝ u x‖ ^ 2) =
      (2 / ((n : ℝ) - 2)) ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
    ring
  linarith

/-- **Sharp whole-space Hardy's inequality** for `n ≥ 3` (Evans, *Partial Differential Equations*,
2nd ed., Section 5.8.4, Theorem 7, printed p. 296 — sharp whole-space form for `C¹` compactly
supported functions):

For every `u : EuclideanSpace ℝ (Fin n) → ℝ` of class `C¹` with compact support, `u² / ‖x‖²` is
integrable on `ℝⁿ` and
`∫ u(x)² / ‖x‖² dx ≤ (2 / (n - 2))² ∫ ‖Du(x)‖² dx`. -/
theorem hardy_inequality_compactSupport {n : ℕ} (hn : 3 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    Integrable (fun x => u x ^ 2 / ‖x‖ ^ 2) volume ∧
      ∫ x, u x ^ 2 / ‖x‖ ^ 2 ≤
        (2 / ((n : ℝ) - 2)) ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k => by dsimp only [ε]; positivity
  let F : ℕ → E n → ℝ≥0∞ := fun k x => ENNReal.ofReal (u x ^ 2 / (‖x‖ ^ 2 + (ε k) ^ 2))
  have hF_meas : ∀ k : ℕ, Measurable (F k) := fun k => by
    have hcont : Continuous (fun x : E n => u x ^ 2 / (‖x‖ ^ 2 + (ε k) ^ 2)) :=
      (hu.continuous.pow 2).div ((continuous_norm.pow 2).add continuous_const) fun x =>
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos k))).ne'
    exact hcont.measurable.ennreal_ofReal
  have hF_mono : Monotone F := fun k j hkj x => by
    apply ENNReal.ofReal_le_ofReal
    have hε_le : ε j ≤ ε k := by
      dsimp only [ε]
      gcongr
    have hsq_le : (ε j) ^ 2 ≤ (ε k) ^ 2 := by
      nlinarith [hε_pos k, hε_pos j]
    exact div_le_div_of_nonneg_left (sq_nonneg _)
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos j))) (by linarith)
  have hF_iSup : ∀ x : E n, x ≠ 0 →
      (⨆ k : ℕ, F k x) = ENNReal.ofReal (u x ^ 2 / ‖x‖ ^ 2) := fun x hx => by
    have hnx : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have htend_ε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have htend_val : Tendsto (fun k => u x ^ 2 / (‖x‖ ^ 2 + (ε k) ^ 2)) atTop
        (𝓝 (u x ^ 2 / ‖x‖ ^ 2)) := by
      have h1 : Tendsto (fun k => ‖x‖ ^ 2 + (ε k) ^ 2) atTop (𝓝 (‖x‖ ^ 2 + 0 ^ 2)) :=
        tendsto_const_nhds.add (htend_ε.pow 2)
      simp only [zero_pow two_ne_zero, add_zero] at h1
      exact tendsto_const_nhds.div h1 hnx.ne'
    have htend_F : Tendsto (fun k => F k x) atTop (𝓝 (ENNReal.ofReal (u x ^ 2 / ‖x‖ ^ 2))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_val
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun k j hkj => hF_mono hkj x) htend_F
  have hF_ae : (fun x => ENNReal.ofReal (u x ^ 2 / ‖x‖ ^ 2)) =ᵐ[volume] fun x => ⨆ k, F k x := by
    have hzero : volume ({(0 : E n)} : Set (E n)) = 0 := by
      have : Nontrivial (E n) := by
        have hpos : 0 < n := by omega
        have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
        infer_instance
      exact measure_singleton 0
    filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
    exact (hF_iSup x (Set.mem_compl_singleton_iff.mp hx)).symm
  let B : ℝ := (2 / ((n : ℝ) - 2)) ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hlint_le : ∫⁻ x, ENNReal.ofReal (u x ^ 2 / ‖x‖ ^ 2) ∂volume ≤ ENNReal.ofReal B := by
    rw [lintegral_congr_ae hF_ae, lintegral_iSup hF_meas hF_mono]
    refine iSup_le fun k => ?_
    have hd_pos_k : ∀ x : E n, 0 < ‖x‖ ^ 2 + (ε k) ^ 2 := fun x =>
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos k))
    have hint_k : Integrable (fun x => u x ^ 2 / (‖x‖ ^ 2 + (ε k) ^ 2)) volume := by
      have hcont : Continuous (fun x => u x ^ 2 / (‖x‖ ^ 2 + (ε k) ^ 2)) :=
        (hu.continuous.pow 2).div ((continuous_norm.pow 2).add continuous_const)
          fun x => (hd_pos_k x).ne'
      have hcs : HasCompactSupport (fun x => u x ^ 2 / (‖x‖ ^ 2 + (ε k) ^ 2)) :=
        HasCompactSupport.of_support_subset_isCompact hsupp fun x hx => by
          simp only [Function.mem_support, ne_eq, div_eq_zero_iff, sq_eq_zero_iff, not_or] at hx
          exact subset_tsupport _ hx.1
      exact hcont.integrable_of_hasCompactSupport hcs
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k
      (ae_of_all _ fun x => div_nonneg (sq_nonneg _) (hd_pos_k x).le)]
    exact ENNReal.ofReal_le_ofReal (hardy_regularized hn hu hsupp (hε_pos k))
  have hmeas_q : Measurable (fun x : E n => u x ^ 2 / ‖x‖ ^ 2) :=
    (hu.continuous.pow 2).measurable.div (continuous_norm.pow 2).measurable
  have hnonneg_q : ∀ x : E n, 0 ≤ u x ^ 2 / ‖x‖ ^ 2 := fun x =>
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hint_q : Integrable (fun x : E n => u x ^ 2 / ‖x‖ ^ 2) volume := by
    refine ⟨hmeas_q.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnonneg_q)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint_q, ?_⟩
  have heq : ENNReal.ofReal (∫ x, u x ^ 2 / ‖x‖ ^ 2) =
      ∫⁻ x, ENNReal.ofReal (u x ^ 2 / ‖x‖ ^ 2) ∂volume :=
    ofReal_integral_eq_lintegral_ofReal hint_q (ae_of_all _ hnonneg_q)
  rw [← ENNReal.ofReal_le_ofReal_iff hB_nonneg, heq]
  exact hlint_le

/-- **Hardy's inequality on a closed ball** for `n ≥ 3` (Evans, *Partial Differential Equations*,
2nd ed., Section 5.8.4, Theorem 7, printed p. 296):

For `n ≥ 3`, there exists a constant `C > 0` depending only on `n` such that for every `r > 0`
and every `u : EuclideanSpace ℝ (Fin n) → ℝ` that is `C¹` on `closedBall 0 r`, `u² / ‖x‖²` is
integrable on `closedBall 0 r` and
`∫ x in closedBall 0 r, u x ^ 2 / ‖x‖ ^ 2 ≤`
`C * ∫ x in closedBall 0 r, (‖Du x‖ ^ 2 + u x ^ 2 / r ^ 2)`.

In Evans, the theorem is stated for `u ∈ H¹(B(0, r))`; here we state it for functions that are
`C¹` on `closedBall 0 r` (following `AnalysisBase.Sobolev.BallPotentialEstimate`). -/
theorem hardy_inequality_closedBall {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ} (_hr : 0 < r) {u : EuclideanSpace ℝ (Fin n) → ℝ},
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r, ContDiffAt ℝ 1 u x) →
      IntegrableOn (fun x => u x ^ 2 / ‖x‖ ^ 2)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) volume ∧
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r, u x ^ 2 / ‖x‖ ^ 2 ≤
        C * ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
          (‖fderiv ℝ u x‖ ^ 2 + u x ^ 2 / r ^ 2) := by
  -- Fix a unit bump function ψ with ψ = 1 on closedBall 0 (1/2) and tsupport ψ = closedBall 0 (3/4)
  let ψ : ContDiffBump (0 : E n) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hψ_cont : Continuous (fun x => ‖fderiv ℝ ψ x‖) :=
    (ψ.contDiff (n := (1 : ℕ∞)).continuous_fderiv one_ne_zero).norm
  have hψ_supp : HasCompactSupport (fun x => ‖fderiv ℝ ψ x‖) :=
    HasCompactSupport.of_support_subset_isCompact (ψ.hasCompactSupport.fderiv ℝ) fun x hx => by
      simp only [Function.mem_support, ne_eq, norm_eq_zero] at hx
      exact subset_tsupport _ hx
  obtain ⟨M, hM_bound⟩ := hψ_cont.bounded_above_of_compact_support hψ_supp
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (hM_bound 0)
  let A : ℝ := (2 / ((n : ℝ) - 2)) ^ 2
  have hA_pos : 0 < A := by
    have : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    dsimp only [A]
    positivity
  let C : ℝ := max (2 * A) (2 * A * M ^ 2 + 4)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {r} hr {u} hu => ?_⟩
  -- Rescaled cutoff φ(x) = ψ(r⁻¹ • x)
  let φ : E n → ℝ := fun x => ψ (r⁻¹ • x)
  have hφ_c1 : ContDiff ℝ 1 φ :=
    (ψ.contDiff (n := (1 : ℕ∞))).comp (contDiff_id.const_smul r⁻¹)
  have hφ_nonneg : ∀ x, 0 ≤ φ x := fun x => ψ.nonneg
  have hφ_le_one : ∀ x, φ x ≤ 1 := fun x => ψ.le_one
  have hφ_one : ∀ x ∈ closedBall (0 : E n) (r / 2), φ x = 1 := fun x hx => by
    apply ψ.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    dsimp only [ψ]
    rw [inv_mul_le_iff₀ hr]
    linarith
  have hφ_tsupp : tsupport φ ⊆ closedBall (0 : E n) (3 / 4 * r) := by
    have hsupp_sub : Function.support φ ⊆ closedBall (0 : E n) (3 / 4 * r) := fun x hx => by
      have hmem : r⁻¹ • x ∈ Function.support ψ := hx
      rw [ψ.support_eq, mem_ball_zero_iff] at hmem
      rw [mem_closedBall_zero_iff]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)] at hmem
      dsimp only [ψ] at hmem
      have := (inv_mul_lt_iff₀ hr).mp hmem
      linarith
    exact closure_minimal hsupp_sub isClosed_closedBall
  have htsupp_ball : tsupport φ ⊆ ball (0 : E n) r := fun x hx => by
    have h1 := mem_closedBall_zero_iff.mp (hφ_tsupp hx)
    rw [mem_ball_zero_iff]
    linarith
  have hφ_fderiv_bound : ∀ x : E n, ‖fderiv ℝ φ x‖ ≤ M / r := fun x => by
    have hlin : HasFDerivAt (fun y : E n => r⁻¹ • y) (r⁻¹ • ContinuousLinearMap.id ℝ (E n)) x :=
      (hasFDerivAt_id x).const_smul r⁻¹
    have hψ_d : HasFDerivAt ψ (fderiv ℝ ψ (r⁻¹ • x)) (r⁻¹ • x) :=
      ((ψ.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero (r⁻¹ • x)).hasFDerivAt
    have hcomp : HasFDerivAt φ
        ((fderiv ℝ ψ (r⁻¹ • x)).comp (r⁻¹ • ContinuousLinearMap.id ℝ (E n))) x :=
      hψ_d.comp x hlin
    rw [hcomp.fderiv]
    calc ‖(fderiv ℝ ψ (r⁻¹ • x)).comp (r⁻¹ • ContinuousLinearMap.id ℝ (E n))‖
        ≤ ‖fderiv ℝ ψ (r⁻¹ • x)‖ * ‖r⁻¹ • ContinuousLinearMap.id ℝ (E n)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * (r⁻¹ * 1) := by
          gcongr
          · simpa using hM_bound (r⁻¹ • x)
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
            exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_nonneg.mpr hr.le)
      _ = M / r := by ring
  -- Define v(x) = φ(x) * u(x); v is C¹ on all of E n with compact support in ball 0 r
  let v : E n → ℝ := fun x => φ x * u x
  have hv_c1 : ContDiff ℝ 1 v := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ ball (0 : E n) r
    · exact (hφ_c1.contDiffAt).mul (hu x (ball_subset_closedBall hx))
    · have hnot : x ∉ tsupport φ := fun h => hx (htsupp_ball h)
      have hloc : v =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_compl_iff.mpr (isClosed_tsupport φ) |>.mem_nhds hnot] with y hy
        have : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [v, this]
      exact contDiffAt_const.congr_of_eventuallyEq hloc
  have hv_supp : HasCompactSupport v := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E n) (3 / 4 * r)) fun x hx => ?_
    have : x ∈ Function.support φ := by
      simp only [Function.mem_support, v, ne_eq, mul_eq_zero, not_or] at hx ⊢
      exact hx.1
    exact hφ_tsupp (subset_tsupport φ this)
  -- Apply whole-space Hardy's inequality to v
  obtain ⟨hv_int, hv_hardy⟩ := hardy_inequality_compactSupport hn hv_c1 hv_supp
  -- Continuity and integrability of u² and ‖Du‖² on closedBall 0 r
  have hu_contOn : ContinuousOn u (closedBall (0 : E n) r) :=
    fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hdu_contOn : ContinuousOn (fderiv ℝ u) (closedBall (0 : E n) r) :=
    fun x hx => ((hu x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hint_u2r : IntegrableOn (fun x => u x ^ 2 / r ^ 2) (closedBall (0 : E n) r) volume :=
    ((hu_contOn.pow 2).div_const (r ^ 2)).integrableOn_compact (isCompact_closedBall _ _)
  have hint_du2 : IntegrableOn (fun x => ‖fderiv ℝ u x‖ ^ 2) (closedBall (0 : E n) r) volume :=
    ((hdu_contOn.norm).pow 2).integrableOn_compact (isCompact_closedBall _ _)
  -- Pointwise domination on closedBall 0 r: u² / ‖x‖² ≤ v² / ‖x‖² + 4 * u² / r²
  have hdom : ∀ x ∈ closedBall (0 : E n) r,
      u x ^ 2 / ‖x‖ ^ 2 ≤ v x ^ 2 / ‖x‖ ^ 2 + 4 * (u x ^ 2 / r ^ 2) := fun x hx => by
    by_cases hle : ‖x‖ ≤ r / 2
    · have hvx : v x = u x := by
        simp [v, hφ_one x (mem_closedBall_zero_iff.mpr hle)]
      rw [hvx]
      have : 0 ≤ 4 * (u x ^ 2 / r ^ 2) := by positivity
      linarith
    · push Not at hle
      have h1 : r ^ 2 / 4 ≤ ‖x‖ ^ 2 := by nlinarith
      have h2 : u x ^ 2 / ‖x‖ ^ 2 ≤ 4 * (u x ^ 2 / r ^ 2) := by
        have hnx_pos : 0 < ‖x‖ ^ 2 := by nlinarith
        rw [div_le_iff₀ hnx_pos]
        have : 4 * (u x ^ 2 / r ^ 2) * ‖x‖ ^ 2 = u x ^ 2 * (4 * ‖x‖ ^ 2 / r ^ 2) := by ring
        rw [this]
        have hge : 1 ≤ 4 * ‖x‖ ^ 2 / r ^ 2 := by
          rw [one_le_div (sq_pos_of_pos hr)]
          linarith
        nlinarith [sq_nonneg (u x)]
      have h3 : 0 ≤ v x ^ 2 / ‖x‖ ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
  -- Deduce integrability of u² / ‖x‖² on closedBall 0 r
  have hu_intOn : IntegrableOn (fun x => u x ^ 2 / ‖x‖ ^ 2) (closedBall (0 : E n) r) volume := by
    have hmeas : AEStronglyMeasurable (fun x => u x ^ 2 / ‖x‖ ^ 2)
        (volume.restrict (closedBall (0 : E n) r)) :=
      (((hu_contOn.pow 2).aemeasurable measurableSet_closedBall).div
        (continuous_norm.pow 2).aemeasurable).aestronglyMeasurable
    refine Integrable.mono' (hv_int.integrableOn.add (hint_u2r.const_mul 4)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hdom x hx
  refine ⟨hu_intOn, ?_⟩
  -- Bound ∫ ‖Dv‖² by ∫_{B(0, r)} (2 ‖Du‖² + 2 M² u² / r²)
  have hdv_bound : ∀ x ∈ closedBall (0 : E n) r,
      ‖fderiv ℝ v x‖ ^ 2 ≤ 2 * ‖fderiv ℝ u x‖ ^ 2 + 2 * M ^ 2 * (u x ^ 2 / r ^ 2) := fun x hx => by
    have hprod : HasFDerivAt v (φ x • fderiv ℝ u x + u x • fderiv ℝ φ x) x :=
      (hφ_c1.differentiable one_ne_zero x).hasFDerivAt.mul
        ((hu x hx).differentiableAt one_ne_zero).hasFDerivAt
    rw [hprod.fderiv]
    have htri : ‖φ x • fderiv ℝ u x + u x • fderiv ℝ φ x‖ ≤
        ‖fderiv ℝ u x‖ + M / r * |u x| := by
      calc ‖φ x • fderiv ℝ u x + u x • fderiv ℝ φ x‖
          ≤ ‖φ x • fderiv ℝ u x‖ + ‖u x • fderiv ℝ φ x‖ := norm_add_le _ _
        _ = |φ x| * ‖fderiv ℝ u x‖ + |u x| * ‖fderiv ℝ φ x‖ := by
            simp [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖fderiv ℝ u x‖ + |u x| * (M / r) := by
            gcongr
            · rw [abs_of_nonneg (hφ_nonneg x)]; exact hφ_le_one x
            · exact hφ_fderiv_bound x
        _ = ‖fderiv ℝ u x‖ + M / r * |u x| := by ring
    have hsq_le : ‖φ x • fderiv ℝ u x + u x • fderiv ℝ φ x‖ ^ 2 ≤
        (‖fderiv ℝ u x‖ + M / r * |u x|) ^ 2 := by
      nlinarith [norm_nonneg (φ x • fderiv ℝ u x + u x • fderiv ℝ φ x)]
    have h2ab : (‖fderiv ℝ u x‖ + M / r * |u x|) ^ 2 ≤
        2 * ‖fderiv ℝ u x‖ ^ 2 + 2 * (M / r * |u x|) ^ 2 := by
      nlinarith [sq_nonneg (‖fderiv ℝ u x‖ - M / r * |u x|)]
    have hrew : 2 * (M / r * |u x|) ^ 2 = 2 * M ^ 2 * (u x ^ 2 / r ^ 2) := by
      have : |u x| ^ 2 = u x ^ 2 := sq_abs (u x)
      field_simp [hr.ne']
      nlinarith [this]
    linarith
  have hdv_zero_out : ∀ x : E n, x ∉ closedBall (0 : E n) r → ‖fderiv ℝ v x‖ ^ 2 = 0 :=
    fun x hx => by
    have hnot : x ∉ tsupport φ := fun h => hx (ball_subset_closedBall (htsupp_ball h))
    have hloc : v =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_compl_iff.mpr (isClosed_tsupport φ) |>.mem_nhds hnot] with y hy
      have : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [v, this]
    rw [hloc.fderiv_eq]
    simp
  have hint_dv_eq : (∫ x, ‖fderiv ℝ v x‖ ^ 2) =
      ∫ x in closedBall (0 : E n) r, ‖fderiv ℝ v x‖ ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hdv_zero_out).symm
  have hint_dv_int : IntegrableOn (fun x => ‖fderiv ℝ v x‖ ^ 2) (closedBall (0 : E n) r) volume :=
    ((hv_c1.continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hint_dv_le : ∫ x, ‖fderiv ℝ v x‖ ^ 2 ≤
      2 * (∫ x in closedBall (0 : E n) r, ‖fderiv ℝ u x‖ ^ 2) +
        2 * M ^ 2 * (∫ x in closedBall (0 : E n) r, u x ^ 2 / r ^ 2) := by
    rw [hint_dv_eq, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_du2.const_mul 2) (hint_u2r.const_mul (2 * M ^ 2))]
    refine setIntegral_mono_on hint_dv_int
      ((hint_du2.const_mul 2).add (hint_u2r.const_mul (2 * M ^ 2)))
      measurableSet_closedBall hdv_bound
  have hint_v_le : ∫ x in closedBall (0 : E n) r, v x ^ 2 / ‖x‖ ^ 2 ≤
      ∫ x, v x ^ 2 / ‖x‖ ^ 2 :=
    setIntegral_le_integral hv_int (ae_of_all _ fun x => div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hmain : ∫ x in closedBall (0 : E n) r, u x ^ 2 / ‖x‖ ^ 2 ≤
      (∫ x in closedBall (0 : E n) r, v x ^ 2 / ‖x‖ ^ 2) +
        4 * ∫ x in closedBall (0 : E n) r, u x ^ 2 / r ^ 2 := by
    rw [← integral_const_mul, ← integral_add hv_int.integrableOn (hint_u2r.const_mul 4)]
    exact setIntegral_mono_on hu_intOn (hv_int.integrableOn.add (hint_u2r.const_mul 4))
      measurableSet_closedBall hdom
  have hI1_nonneg : 0 ≤ ∫ x in closedBall (0 : E n) r, ‖fderiv ℝ u x‖ ^ 2 :=
    setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _
  have hI2_nonneg : 0 ≤ ∫ x in closedBall (0 : E n) r, u x ^ 2 / r ^ 2 :=
    setIntegral_nonneg measurableSet_closedBall fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hC1 : 2 * A ≤ C := le_max_left _ _
  have hC2 : 2 * A * M ^ 2 + 4 ≤ C := le_max_right _ _
  rw [integral_add hint_du2 hint_u2r]
  calc ∫ x in closedBall (0 : E n) r, u x ^ 2 / ‖x‖ ^ 2
      ≤ (∫ x, v x ^ 2 / ‖x‖ ^ 2) + 4 * ∫ x in closedBall (0 : E n) r, u x ^ 2 / r ^ 2 := by
        linarith
    _ ≤ A * (∫ x, ‖fderiv ℝ v x‖ ^ 2) + 4 * ∫ x in closedBall (0 : E n) r, u x ^ 2 / r ^ 2 := by
        linarith
    _ ≤ A * (2 * (∫ x in closedBall (0 : E n) r, ‖fderiv ℝ u x‖ ^ 2) +
          2 * M ^ 2 * (∫ x in closedBall (0 : E n) r, u x ^ 2 / r ^ 2)) +
          4 * ∫ x in closedBall (0 : E n) r, u x ^ 2 / r ^ 2 := by
        gcongr
    _ = (2 * A) * (∫ x in closedBall (0 : E n) r, ‖fderiv ℝ u x‖ ^ 2) +
          (2 * A * M ^ 2 + 4) * (∫ x in closedBall (0 : E n) r, u x ^ 2 / r ^ 2) := by
        ring
    _ ≤ C * (∫ x in closedBall (0 : E n) r, ‖fderiv ℝ u x‖ ^ 2) +
          C * (∫ x in closedBall (0 : E n) r, u x ^ 2 / r ^ 2) := by
        gcongr
    _ = C * ((∫ x in closedBall (0 : E n) r, ‖fderiv ℝ u x‖ ^ 2) +
          ∫ x in closedBall (0 : E n) r, u x ^ 2 / r ^ 2) := by
        ring

end AnalysisBase.Sobolev
