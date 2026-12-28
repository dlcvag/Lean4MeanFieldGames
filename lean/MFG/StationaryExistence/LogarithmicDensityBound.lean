/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import AnalysisBase.Sobolev.CylinderGreen
import AnalysisBase.Domains.BoxIntegrationByParts
import AnalysisBase.Domains.TorusCellCalculus

/-!
# `H¹` Bound on `ln m` for Stationary Mean-Field Games with Logarithmic Coupling

This file formalizes Chapter 7, §7.3, Proposition 7.4 (equations (7.7)–(7.8), printed p. 75) of
Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), for
classical `C²` spatially periodic positive solutions `(u, m)` on the flat torus `𝕋ᵈ`:

- `MFG.StationaryExistence.logarithmic_mfg_log_density_h1_bound`: uniform bounds on
  `|∫ ln m|` and `∫ |D(ln m)|²` depending only on `‖V‖_{L^∞}` and `|Hbar|`.
-/

namespace MFG.StationaryExistence

open MeasureTheory Set
open AnalysisBase.Sobolev.CylinderGreen (integral_partialDeriv_eq_zero_c1 periodic_cell_integration_by_parts_c1)
open AnalysisBase.Domains.CellCalculus
  (integral_one_euclideanCell contDiff_one_partialDeriv)

private abbrev E' (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Private helpers -/

private lemma partialDeriv_inv' {d : ℕ} {m : E' d → ℝ}
    (hm : Differentiable ℝ m) (hm_pos : ∀ x, 0 < m x) (i : Fin d) (x : E' d) :
    AnalysisBase.Domains.partialDeriv i (fun y => (m y)⁻¹) x =
      -(AnalysisBase.Domains.partialDeriv i m x) / (m x) ^ 2 := by
  unfold AnalysisBase.Domains.partialDeriv
  have hd : HasDerivAt (fun z : ℝ => z⁻¹) (-(m x ^ 2)⁻¹) (m x) :=
    hasDerivAt_inv (hm_pos x).ne'
  have hc := hd.comp_hasFDerivAt x (hm x).hasFDerivAt
  have hf' : fderiv ℝ (fun y => (m y)⁻¹) x = (-(m x ^ 2)⁻¹) • fderiv ℝ m x := hc.fderiv
  rw [hf', smul_apply, smul_eq_mul]
  ring

private lemma partialDeriv_log' {d : ℕ} {m : E' d → ℝ}
    (hm : Differentiable ℝ m) (hm_pos : ∀ x, 0 < m x) (i : Fin d) (x : E' d) :
    AnalysisBase.Domains.partialDeriv i (fun y => Real.log (m y)) x =
      AnalysisBase.Domains.partialDeriv i m x / m x := by
  unfold AnalysisBase.Domains.partialDeriv
  have hd : HasDerivAt Real.log (m x)⁻¹ (m x) := Real.hasDerivAt_log (hm_pos x).ne'
  have hc := hd.comp_hasFDerivAt x (hm x).hasFDerivAt
  have hf' : fderiv ℝ (fun y => Real.log (m y)) x = (m x)⁻¹ • fderiv ℝ m x := hc.fderiv
  rw [hf', smul_apply, smul_eq_mul, inv_mul_eq_div]

/-! ### Proposition 7.4 (printed p. 75) -/

/-- **GPV §7.3, Proposition 7.4** (equations (7.7)–(7.8), printed p. 75):
For `MV ≥ 0` and `Hbar : ℝ`, there exists `C > 0` (depending only on `MV` and `|Hbar|`,
quantified before the solution) such that any `C²` spatially periodic positive solution `(u, m)`
of the stationary logarithmic MFG system (7.7) with `∫ m = 1` and `|V| ≤ MV` satisfies
`|∫ ln m| ≤ C` and `∫ |D(ln m)|² ≤ C`. -/
theorem logarithmic_mfg_log_density_h1_bound {d : ℕ} {MV Hbar : ℝ} (hMV : 0 ≤ MV) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u m V : EuclideanSpace ℝ (Fin d) → ℝ},
        ContDiff ℝ 2 u → AnalysisBase.Domains.IsPeriodic u →
        ContDiff ℝ 2 m → AnalysisBase.Domains.IsPeriodic m →
        (∀ x, 0 < m x) →
        (∫ x in AnalysisBase.Domains.euclideanCell d, m x) = 1 →
        Continuous V → (∀ x, |V x| ≤ MV) →
        (∀ x,
          -(∑ i : Fin d,
              AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x) +
            (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i u x) ^ 2) / 2 + V x =
            Hbar + Real.log (m x)) →
        (∀ x,
          -(∑ i : Fin d,
              AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x) -
            (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
              (fun y => m y * AnalysisBase.Domains.partialDeriv i u y) x) = 0) →
        |∫ x in AnalysisBase.Domains.euclideanCell d, Real.log (m x)| ≤ C ∧
          (∫ x in AnalysisBase.Domains.euclideanCell d,
            ∑ i : Fin d,
              (AnalysisBase.Domains.partialDeriv i (fun y => Real.log (m y)) x) ^ 2) ≤ C := by
  let C : ℝ := 2 * (MV + |Hbar|) + 1
  have hC_pos : 0 < C := by
    dsimp only [C]
    have := abs_nonneg Hbar
    linarith
  refine ⟨C, hC_pos, fun {u} {m} {V} hu hu_per hm hm_per hm_pos hm_mass hV_cont hV_bdd
    hHJ hFP => ?_⟩
  -- Step 1: Integrate HJ equation (7.7) over euclideanCell d
  have hint_lu_i : ∀ i : Fin d, IntegrableOn
      (fun x => AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x)
      (AnalysisBase.Domains.euclideanCell d) := fun i =>
    AnalysisBase.Domains.integrableOn_euclideanCell
      (((contDiff_one_partialDeriv hu i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hint_lu : IntegrableOn
      (fun x => ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x)
      (AnalysisBase.Domains.euclideanCell d) :=
    integrable_finsetSum Finset.univ fun i _ => hint_lu_i i
  have hlap_u0 : (∫ x in AnalysisBase.Domains.euclideanCell d,
      ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x) = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ => hint_lu_i i]
    exact Finset.sum_eq_zero fun i _ =>
      integral_partialDeriv_eq_zero_c1
        (contDiff_one_partialDeriv hu i) (AnalysisBase.Domains.IsPeriodic.partialDeriv hu_per i) i
  have hint_du2 : IntegrableOn
      (fun x => (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i u x) ^ 2) / 2)
      (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell
      ((continuous_finsetSum Finset.univ fun i _ =>
        (contDiff_one_partialDeriv hu i).continuous.pow 2).div_const 2)
  have hint_V : IntegrableOn V (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell hV_cont
  have hint_log : IntegrableOn (fun x => Real.log (m x))
      (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell
      (hm.continuous.log fun x => (hm_pos x).ne')
  have hint_H : IntegrableOn (fun _ : E' d => Hbar) (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell continuous_const
  have hint_lu_neg : IntegrableOn
      (fun x => -(∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x))
      (AnalysisBase.Domains.euclideanCell d) := hint_lu.neg
  have hint_lu_du2 : IntegrableOn
      (fun x => -(∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x) +
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i u x) ^ 2) / 2)
      (AnalysisBase.Domains.euclideanCell d) := hint_lu_neg.add hint_du2
  have hHJ_int :
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i u x) ^ 2) / 2) +
      (∫ x in AnalysisBase.Domains.euclideanCell d, V x) =
      Hbar + ∫ x in AnalysisBase.Domains.euclideanCell d, Real.log (m x) := by
    have hI := integral_congr_ae (μ := volume.restrict (AnalysisBase.Domains.euclideanCell d))
      (Filter.Eventually.of_forall hHJ)
    rw [integral_add hint_lu_du2 hint_V, integral_add hint_lu_neg hint_du2,
      integral_neg, hlap_u0, neg_zero, zero_add,
      integral_add hint_H hint_log,
      show (fun _ : E' d => Hbar) = fun _ => Hbar * 1 by ext; ring,
      integral_const_mul, integral_one_euclideanCell, mul_one] at hI
    exact hI
  -- Step 2: Upper bound ∫ log m ≤ 0 from log y ≤ y - 1 and ∫ m = 1
  have hlog_le0 : (∫ x in AnalysisBase.Domains.euclideanCell d, Real.log (m x)) ≤ 0 := by
    have hint_m : IntegrableOn m (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell hm.continuous
    have hint_1 : IntegrableOn (fun _ : E' d => (1 : ℝ))
        (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell continuous_const
    calc (∫ x in AnalysisBase.Domains.euclideanCell d, Real.log (m x))
        ≤ ∫ x in AnalysisBase.Domains.euclideanCell d, (m x - 1) :=
          integral_mono hint_log (hint_m.sub hint_1) fun x =>
            Real.log_le_sub_one_of_pos (hm_pos x)
      _ = (∫ x in AnalysisBase.Domains.euclideanCell d, m x) -
            (∫ _x in AnalysisBase.Domains.euclideanCell d, (1 : ℝ)) :=
          integral_sub hint_m hint_1
      _ = 0 := by rw [hm_mass, integral_one_euclideanCell, sub_self]
  -- Bounds on ∫ V, |∫ log m|, and ∫ |Du|²
  have hV_int_le : |∫ x in AnalysisBase.Domains.euclideanCell d, V x| ≤ MV := by
    have hint_MV : IntegrableOn (fun _ : E' d => MV) (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell continuous_const
    have h1 : (∫ x in AnalysisBase.Domains.euclideanCell d, V x) ≤ MV := by
      calc (∫ x in AnalysisBase.Domains.euclideanCell d, V x)
          ≤ ∫ _x in AnalysisBase.Domains.euclideanCell d, MV :=
            integral_mono hint_V hint_MV fun x => (abs_le.mp (hV_bdd x)).2
        _ = MV := by
            rw [show (fun _ : E' d => MV) = fun _ => MV * 1 by ext; ring,
              integral_const_mul, integral_one_euclideanCell, mul_one]
    have h2 : -MV ≤ ∫ x in AnalysisBase.Domains.euclideanCell d, V x := by
      calc -MV
          = ∫ _x in AnalysisBase.Domains.euclideanCell d, (-MV) := by
            rw [show (fun _ : E' d => -MV) = fun _ => (-MV) * 1 by ext; ring,
              integral_const_mul, integral_one_euclideanCell, mul_one]
        _ ≤ ∫ x in AnalysisBase.Domains.euclideanCell d, V x :=
            integral_mono hint_MV.neg hint_V fun x => (abs_le.mp (hV_bdd x)).1
    exact abs_le.mpr ⟨h2, h1⟩
  have hdu2_nn : 0 ≤ ∫ x in AnalysisBase.Domains.euclideanCell d,
      (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i u x) ^ 2) / 2 :=
    integral_nonneg fun x => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_two
  have habs_V := abs_le.mp hV_int_le
  have habs_H := le_abs_self Hbar
  have habs_H_neg := neg_le_abs Hbar
  have hlog_abs : |∫ x in AnalysisBase.Domains.euclideanCell d, Real.log (m x)| ≤
      MV + |Hbar| := by
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hdu2_bound :
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        ∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i u x) ^ 2) ≤
      2 * (MV + |Hbar|) := by
    have hdiv2 :
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i u x) ^ 2) / 2) =
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          ∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i u x) ^ 2) / 2 :=
      integral_div 2 _
    linarith
  -- Step 3: Multiply FP equation (7.7) by 1 / m and integrate by parts
  have hinv_cd : ContDiff ℝ 1 (fun y => (m y)⁻¹) :=
    contDiff_iff_contDiffAt.mpr fun y =>
      (hm.of_le (by norm_num)).contDiffAt.inv (hm_pos y).ne'
  have hinv_per : AnalysisBase.Domains.IsPeriodic (fun y => (m y)⁻¹) := fun k y => by
    dsimp only; rw [hm_per k y]
  have hibp_m : ∀ i : Fin d,
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x * (m x)⁻¹) =
      ∫ x in AnalysisBase.Domains.euclideanCell d,
        (AnalysisBase.Domains.partialDeriv i (fun y => Real.log (m y)) x) ^ 2 := by
    intro i
    rw [periodic_cell_integration_by_parts_c1
      (contDiff_one_partialDeriv hm i) hinv_cd (AnalysisBase.Domains.IsPeriodic.partialDeriv hm_per i) hinv_per i,
      ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [partialDeriv_inv' (hm.differentiable (by norm_num)) hm_pos i x,
      partialDeriv_log' (hm.differentiable (by norm_num)) hm_pos i x]
    ring
  have hibp_div : ∀ i : Fin d,
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i
          (fun y => m y * AnalysisBase.Domains.partialDeriv i u y) x * (m x)⁻¹) =
      ∫ x in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i u x *
          AnalysisBase.Domains.partialDeriv i (fun y => Real.log (m y)) x := by
    intro i
    have hcd : ContDiff ℝ 1 (fun y => m y * AnalysisBase.Domains.partialDeriv i u y) :=
      (hm.of_le (by norm_num)).mul (contDiff_one_partialDeriv hu i)
    have hper : AnalysisBase.Domains.IsPeriodic
        (fun y => m y * AnalysisBase.Domains.partialDeriv i u y) := fun k y => by
      dsimp only; rw [hm_per k y, AnalysisBase.Domains.IsPeriodic.partialDeriv hu_per i k y]
    rw [periodic_cell_integration_by_parts_c1 hcd hinv_cd hper hinv_per i, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [partialDeriv_inv' (hm.differentiable (by norm_num)) hm_pos i x,
      partialDeriv_log' (hm.differentiable (by norm_num)) hm_pos i x]
    field_simp [(hm_pos x).ne']
  have hint_lm_i : ∀ i : Fin d, IntegrableOn
      (fun x =>
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x * (m x)⁻¹)
      (AnalysisBase.Domains.euclideanCell d) := fun i =>
    AnalysisBase.Domains.integrableOn_euclideanCell
      ((((contDiff_one_partialDeriv hm i).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).mul hinv_cd.continuous)
  have hint_div_i : ∀ i : Fin d, IntegrableOn
      (fun x => AnalysisBase.Domains.partialDeriv i
        (fun y => m y * AnalysisBase.Domains.partialDeriv i u y) x * (m x)⁻¹)
      (AnalysisBase.Domains.euclideanCell d) := fun i =>
    AnalysisBase.Domains.integrableOn_euclideanCell
      (((((hm.of_le (by norm_num)).mul
        (contDiff_one_partialDeriv hu i)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).mul hinv_cd.continuous)
  have hint_lm : IntegrableOn
      (fun x => ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x * (m x)⁻¹)
      (AnalysisBase.Domains.euclideanCell d) :=
    integrable_finsetSum Finset.univ fun i _ => hint_lm_i i
  have hint_lm_neg : IntegrableOn
      (fun x => -(∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x * (m x)⁻¹))
      (AnalysisBase.Domains.euclideanCell d) := hint_lm.neg
  have hint_div : IntegrableOn
      (fun x => ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
        (fun y => m y * AnalysisBase.Domains.partialDeriv i u y) x * (m x)⁻¹)
      (AnalysisBase.Domains.euclideanCell d) :=
    integrable_finsetSum Finset.univ fun i _ => hint_div_i i
  have hFP_inv : ∀ x : E' d,
      -(∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x * (m x)⁻¹) -
      (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
        (fun y => m y * AnalysisBase.Domains.partialDeriv i u y) x * (m x)⁻¹) = 0 := fun x => by
    have := congr_arg (· * (m x)⁻¹) (hFP x)
    rw [zero_mul, sub_mul, neg_mul, Finset.sum_mul, Finset.sum_mul] at this
    exact this
  have hFP_int :
      (∑ i : Fin d, ∫ x in AnalysisBase.Domains.euclideanCell d,
        (AnalysisBase.Domains.partialDeriv i (fun y => Real.log (m y)) x) ^ 2) +
      (∑ i : Fin d, ∫ x in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i u x *
          AnalysisBase.Domains.partialDeriv i (fun y => Real.log (m y)) x) = 0 := by
    have hI := integral_congr_ae (μ := volume.restrict (AnalysisBase.Domains.euclideanCell d))
      (Filter.Eventually.of_forall hFP_inv)
    rw [integral_zero, integral_sub hint_lm_neg hint_div, integral_neg,
      integral_finsetSum Finset.univ fun i _ => hint_lm_i i,
      integral_finsetSum Finset.univ fun i _ => hint_div_i i] at hI
    simp_rw [hibp_m, hibp_div] at hI
    linarith
  -- Step 4: Young's inequality: ∫ |D(log m)|² ≤ ∫ |Du|² ≤ 2 (MV + |Hbar|)
  have hlog_grad_i : ∀ i : Fin d, Continuous
      (AnalysisBase.Domains.partialDeriv i (fun y => Real.log (m y))) := fun i => by
    have hfun : AnalysisBase.Domains.partialDeriv i (fun y => Real.log (m y)) =
        fun x => AnalysisBase.Domains.partialDeriv i m x / m x :=
      funext fun x => partialDeriv_log' (hm.differentiable (by norm_num)) hm_pos i x
    rw [hfun]
    exact (contDiff_one_partialDeriv hm i).continuous.div hm.continuous fun x => (hm_pos x).ne'
  have hint_dlog2_i : ∀ i : Fin d, IntegrableOn
      (fun x => (AnalysisBase.Domains.partialDeriv i (fun y => Real.log (m y)) x) ^ 2)
      (AnalysisBase.Domains.euclideanCell d) := fun i =>
    AnalysisBase.Domains.integrableOn_euclideanCell ((hlog_grad_i i).pow 2)
  have hint_cross_i : ∀ i : Fin d, IntegrableOn
      (fun x => AnalysisBase.Domains.partialDeriv i u x *
        AnalysisBase.Domains.partialDeriv i (fun y => Real.log (m y)) x)
      (AnalysisBase.Domains.euclideanCell d) := fun i =>
    AnalysisBase.Domains.integrableOn_euclideanCell
      ((contDiff_one_partialDeriv hu i).continuous.mul (hlog_grad_i i))
  have hint_du2_i : ∀ i : Fin d, IntegrableOn
      (fun x => (AnalysisBase.Domains.partialDeriv i u x) ^ 2)
      (AnalysisBase.Domains.euclideanCell d) := fun i =>
    AnalysisBase.Domains.integrableOn_euclideanCell
      ((contDiff_one_partialDeriv hu i).continuous.pow 2)
  have hyoung :
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        ∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => Real.log (m y)) x) ^ 2) ≤
      ∫ x in AnalysisBase.Domains.euclideanCell d,
        ∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i u x) ^ 2 := by
    rw [integral_finsetSum Finset.univ fun i _ => hint_dlog2_i i,
      integral_finsetSum Finset.univ fun i _ => hint_du2_i i]
    have hstep : ∀ i : Fin d,
        -(∫ x in AnalysisBase.Domains.euclideanCell d,
          AnalysisBase.Domains.partialDeriv i u x *
            AnalysisBase.Domains.partialDeriv i (fun y => Real.log (m y)) x) ≤
        (1 / 2) * (∫ x in AnalysisBase.Domains.euclideanCell d,
          (AnalysisBase.Domains.partialDeriv i (fun y => Real.log (m y)) x) ^ 2) +
        (1 / 2) * (∫ x in AnalysisBase.Domains.euclideanCell d,
          (AnalysisBase.Domains.partialDeriv i u x) ^ 2) := fun i => by
      calc -(∫ x in AnalysisBase.Domains.euclideanCell d,
              AnalysisBase.Domains.partialDeriv i u x *
                AnalysisBase.Domains.partialDeriv i (fun y => Real.log (m y)) x)
          = ∫ x in AnalysisBase.Domains.euclideanCell d,
              -(AnalysisBase.Domains.partialDeriv i u x *
                AnalysisBase.Domains.partialDeriv i (fun y => Real.log (m y)) x) :=
            (integral_neg _).symm
        _ ≤ ∫ x in AnalysisBase.Domains.euclideanCell d,
              ((1 / 2) * (AnalysisBase.Domains.partialDeriv i (fun y => Real.log (m y)) x) ^ 2 +
                (1 / 2) * (AnalysisBase.Domains.partialDeriv i u x) ^ 2) :=
            integral_mono (hint_cross_i i).neg
              (((hint_dlog2_i i).const_mul _).add ((hint_du2_i i).const_mul _))
              fun x => by
                have := sq_nonneg
                  (AnalysisBase.Domains.partialDeriv i (fun y => Real.log (m y)) x +
                    AnalysisBase.Domains.partialDeriv i u x)
                linarith
        _ = (1 / 2) * (∫ x in AnalysisBase.Domains.euclideanCell d,
              (AnalysisBase.Domains.partialDeriv i (fun y => Real.log (m y)) x) ^ 2) +
            (1 / 2) * (∫ x in AnalysisBase.Domains.euclideanCell d,
              (AnalysisBase.Domains.partialDeriv i u x) ^ 2) := by
            rw [integral_add ((hint_dlog2_i i).const_mul _) ((hint_du2_i i).const_mul _),
              integral_const_mul, integral_const_mul]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    linarith
  exact ⟨by dsimp only [C]; linarith, by dsimp only [C]; linarith⟩

end MFG.StationaryExistence
