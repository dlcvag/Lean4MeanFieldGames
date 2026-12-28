/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.MorreyC1Riesz
import AnalysisBase.Sobolev.RieszPotentialLp

/-!
# Potential Representations and Morrey Oscillation Estimates

This file proves the potential representation and oscillation estimates for `C¹` functions
from Gilbarg & Trudinger, *Elliptic Partial Differential Equations of Second Order*
(Classics in Mathematics, Springer, 2001), Chapter 7, Sections 7.8–7.9:

* `gt_potential_representation_c1_compactSupport` (Lemma 7.14, p. 161): potential
  representation of a compactly supported `C¹` function in terms of its gradient.
* `gt_convex_potential_estimate_c1` (Lemma 7.16, pp. 162–163): pointwise oscillation
  estimate against averages on subsets of convex bounded domains.
* `gt_morrey_oscillation_c1` (Theorem 7.19, p. 165): Morrey oscillation estimate on
  balls for `C¹` functions whose gradient satisfies a Morrey growth condition.
-/

set_option autoImplicit false

namespace AnalysisBase.Sobolev

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Polar-coordinate integration bridges around an arbitrary center `x` -/

private lemma lintegral_polar_center {n : ℕ} (hn : 0 < n) (x : E n)
    {g : E n → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y : E n, g y =
      ∫⁻ ω : sphere (0 : E n) 1,
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * g (x + r • (ω : E n))
          ∂volume ∂volume.toSphere := by
  have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  have hdim : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  -- Step 1: translate by `x`
  have h1 : ∫⁻ y : E n, g y = ∫⁻ z : E n, g (x + z) := by
    have hmp := measurePreserving_add_left (volume : Measure (E n)) x
    exact (hmp.lintegral_comp_emb (measurableEmbedding_addLeft x) g).symm
  -- Step 2: pass to `{0}ᶜ`
  have hne0_ae : ∀ᵐ z : E n ∂volume, z ∈ ({(0 : E n)}ᶜ : Set (E n)) :=
    compl_mem_ae_iff.mpr (measure_singleton 0)
  have h2 : ∫⁻ z : E n, g (x + z) =
      ∫⁻ z : ({(0 : E n)}ᶜ : Set (E n)), g (x + z.1) ∂(volume.comap Subtype.val) := by
    have hs : MeasurableSet ({(0 : E n)}ᶜ : Set (E n)) := (measurableSet_singleton 0).compl
    have hmp_sub := measurePreserving_subtype_coe (μa := (volume : Measure (E n))) hs
    conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hne0_ae]
    exact (hmp_sub.lintegral_comp_emb (MeasurableEmbedding.subtype_coe hs)
      (fun z : E n => g (x + z))).symm
  -- Step 3: apply `homeomorphUnitSphereProd`
  have hmp_pol : MeasurePreserving (homeomorphUnitSphereProd (E n))
      (volume.comap Subtype.val) (volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    have h := (volume : Measure (E n)).measurePreserving_homeomorphUnitSphereProd
    rwa [hdim] at h
  have h3 : ∫⁻ z : ({(0 : E n)}ᶜ : Set (E n)), g (x + z.1) ∂(volume.comap Subtype.val) =
      ∫⁻ p : sphere (0 : E n) 1 × Ioi (0 : ℝ), g (x + p.2.1 • p.1.1)
        ∂(volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    rw [← hmp_pol.lintegral_comp_emb
      (Homeomorph.measurableEmbedding (homeomorphUnitSphereProd (E n)))
      (fun p : sphere (0 : E n) 1 × Ioi (0 : ℝ) => g (x + p.2.1 • p.1.1))]
    refine lintegral_congr fun z => ?_
    have hz0 : (z : E n) ≠ 0 := z.2
    have hz : ((homeomorphUnitSphereProd (E n) z).2 : ℝ) •
        ((homeomorphUnitSphereProd (E n) z).1 : E n) = z.1 := by
      simpa [homeomorphUnitSphereProd] using smul_inv_smul₀ (norm_ne_zero_iff.mpr hz0) z.1
    rw [hz]
  -- Step 4: Tonelli + unfold `volumeIoiPow`
  have h4 : ∫⁻ p : sphere (0 : E n) 1 × Ioi (0 : ℝ), g (x + p.2.1 • p.1.1)
        ∂(volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) =
      ∫⁻ ω : sphere (0 : E n) 1,
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * g (x + r • (ω : E n))
          ∂volume ∂volume.toSphere := by
    have hmeas_prod : Measurable (fun p : sphere (0 : E n) 1 × Ioi (0 : ℝ) =>
        g (x + p.2.1 • p.1.1)) := by
      refine hg.comp ?_
      have hc : Continuous (fun p : sphere (0 : E n) 1 × Ioi (0 : ℝ) =>
          x + p.2.1 • p.1.1) := by fun_prop
      exact hc.measurable
    rw [lintegral_prod _ hmeas_prod.aemeasurable]
    refine lintegral_congr fun ω => ?_
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul₀
      ((measurable_subtype_coe.pow_const (n - 1)).ennreal_ofReal.aemeasurable)
      (by
        have hc : Continuous (fun r : Ioi (0 : ℝ) => x + r.1 • (ω : E n)) := by fun_prop
        exact (hg.comp hc.measurable).aemeasurable)]
    have hmp_Ioi := measurePreserving_subtype_coe (μa := (volume : Measure ℝ))
      (measurableSet_Ioi (a := (0 : ℝ)))
    simpa [Pi.mul_apply] using hmp_Ioi.lintegral_comp_emb
      (MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ))))
      (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) * g (x + r • (ω : E n)))
  exact h1.trans (h2.trans (h3.trans h4))

private lemma integral_polar_center {n : ℕ} (hn : 0 < n) (x : E n)
    {h : E n → ℝ} (hh : Integrable h volume) :
    ∫ y : E n, h y =
      ∫ ω : sphere (0 : E n) 1,
        ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * h (x + r • (ω : E n))
          ∂volume ∂volume.toSphere := by
  have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  have hdim : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  -- Step 1: translate by `x`
  have hmp_add := measurePreserving_add_left (volume : Measure (E n)) x
  have hh_add : Integrable (fun z : E n => h (x + z)) volume :=
    (hmp_add.integrable_comp_emb (measurableEmbedding_addLeft x)).mpr hh
  have h1 : ∫ y : E n, h y = ∫ z : E n, h (x + z) :=
    (hmp_add.integral_comp (measurableEmbedding_addLeft x) h).symm
  -- Step 2: pass to `{0}ᶜ`
  have hs_ne0 : MeasurableSet ({(0 : E n)}ᶜ : Set (E n)) := (measurableSet_singleton 0).compl
  have hemb_ne0 : MeasurableEmbedding (Subtype.val : ({(0 : E n)}ᶜ : Set (E n)) → E n) :=
    MeasurableEmbedding.subtype_coe hs_ne0
  have hmp_sub := measurePreserving_subtype_coe (μa := (volume : Measure (E n))) hs_ne0
  have hne0_ae : ∀ᵐ z : E n ∂volume, z ∈ ({(0 : E n)}ᶜ : Set (E n)) :=
    compl_mem_ae_iff.mpr (measure_singleton 0)
  have hh_ne0 : Integrable (fun z : ({(0 : E n)}ᶜ : Set (E n)) => h (x + z.1))
      (volume.comap Subtype.val) :=
    (hmp_sub.integrable_comp_emb hemb_ne0).mpr hh_add.integrableOn
  have h2 : ∫ z : E n, h (x + z) =
      ∫ z : ({(0 : E n)}ᶜ : Set (E n)), h (x + z.1) ∂(volume.comap Subtype.val) := by
    conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hne0_ae]
    exact (hmp_sub.integral_comp hemb_ne0 (fun z : E n => h (x + z))).symm
  -- Step 3: apply `homeomorphUnitSphereProd`
  have hmp_pol : MeasurePreserving (homeomorphUnitSphereProd (E n))
      (volume.comap Subtype.val) (volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    have h := (volume : Measure (E n)).measurePreserving_homeomorphUnitSphereProd
    rwa [hdim] at h
  have hz_eq : ∀ z : ({(0 : E n)}ᶜ : Set (E n)),
      ((homeomorphUnitSphereProd (E n) z).2 : ℝ) •
        ((homeomorphUnitSphereProd (E n) z).1 : E n) = z.1 := fun z => by
    have hz0 : (z : E n) ≠ 0 := z.2
    simpa [homeomorphUnitSphereProd] using smul_inv_smul₀ (norm_ne_zero_iff.mpr hz0) z.1
  have hh_prod : Integrable (fun p : sphere (0 : E n) 1 × Ioi (0 : ℝ) => h (x + p.2.1 • p.1.1))
      (volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    refine (hmp_pol.integrable_comp_emb
      (Homeomorph.measurableEmbedding (homeomorphUnitSphereProd (E n)))).mp ?_
    refine hh_ne0.congr (Eventually.of_forall fun z => ?_)
    dsimp only [Function.comp_apply]
    rw [hz_eq z]
  have h3 : ∫ z : ({(0 : E n)}ᶜ : Set (E n)), h (x + z.1) ∂(volume.comap Subtype.val) =
      ∫ p : sphere (0 : E n) 1 × Ioi (0 : ℝ), h (x + p.2.1 • p.1.1)
        ∂(volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    rw [← hmp_pol.integral_comp (Homeomorph.measurableEmbedding (homeomorphUnitSphereProd (E n)))
      (fun p : sphere (0 : E n) 1 × Ioi (0 : ℝ) => h (x + p.2.1 • p.1.1))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hz_eq z]
  -- Step 4: Fubini + unfold `volumeIoiPow`
  have h4 : ∫ p : sphere (0 : E n) 1 × Ioi (0 : ℝ), h (x + p.2.1 • p.1.1)
        ∂(volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) =
      ∫ ω : sphere (0 : E n) 1,
        ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * h (x + r • (ω : E n))
          ∂volume ∂volume.toSphere := by
    rw [integral_prod _ hh_prod]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [Measure.volumeIoiPow,
      integral_withDensity_eq_integral_toReal_smul
        ((measurable_subtype_coe.pow_const (n - 1)).ennreal_ofReal)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hemb_Ioi : MeasurableEmbedding (Subtype.val : Ioi (0 : ℝ) → ℝ) :=
      MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ)))
    have hmp_Ioi := measurePreserving_subtype_coe (μa := (volume : Measure ℝ))
      (measurableSet_Ioi (a := (0 : ℝ)))
    rw [← hmp_Ioi.integral_comp hemb_Ioi
      (fun r : ℝ => r ^ (n - 1) * h (x + r • (ω : E n)))]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (pow_nonneg r.2.out.le _), smul_eq_mul]
  exact h1.trans (h2.trans (h3.trans h4))

/-! ### Lemma 7.14: Potential representation for compactly supported `C¹` functions -/

private lemma sum_coord_fderiv_eq {n : ℕ} (L : E n →L[ℝ] ℝ) (v : E n) :
    ∑ j : Fin n, v j * L (EuclideanSpace.single j 1) = L v := by
  have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]

/-- **Gilbarg–Trudinger, Lemma 7.14 (p. 161).**
For `0 < n`, `u : ℝⁿ → ℝ` of class `C¹` with compact support, and every `x ∈ ℝⁿ`, the
gradient potential integrand is integrable on `ℝⁿ` and
`u x = (1 / (n * ω_n)) * ∫ (∑ j, (x j - y j) * ∂_j u(y)) / ‖x - y‖ⁿ dy`. -/
theorem gt_potential_representation_c1_compactSupport {n : ℕ} (hn : 0 < n)
    {u : E n → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) (x : E n) :
    Integrable (fun y : E n =>
      (∑ j : Fin n, (x j - y j) * fderiv ℝ u y (EuclideanSpace.single j 1)) / ‖x - y‖ ^ n)
      volume ∧
    u x = (1 / ((n : ℝ) * volume.real (ball (0 : E n) 1))) *
      ∫ y : E n,
        (∑ j : Fin n, (x j - y j) * fderiv ℝ u y (EuclideanSpace.single j 1)) / ‖x - y‖ ^ n := by
  have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdim : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  set F : E n → ℝ := fun y =>
    (∑ j : Fin n, (x j - y j) * fderiv ℝ u y (EuclideanSpace.single j 1)) / ‖x - y‖ ^ n
  have hF_eq : ∀ y : E n, F y = fderiv ℝ u y (x - y) / ‖x - y‖ ^ n := fun y => by
    dsimp [F]
    congr 1
    simpa [PiLp.sub_apply] using sum_coord_fderiv_eq (fderiv ℝ u y) (x - y)
  -- Choose `R > 0` with `tsupport u ⊆ ball x R`.
  obtain ⟨R, hR_pos, hR_sub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport u ⊆ ball x R := by
    obtain ⟨C, hC⟩ := hsupp.isBounded.subset_closedBall x
    refine ⟨max C 0 + 1, by positivity, ?_⟩
    exact hC.trans (closedBall_subset_ball (by linarith [le_max_left C 0]))
  have hu_zero_out : ∀ y : E n, y ∉ ball x R → u y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun hmem => hy (hR_sub hmem)
  have hfd_zero_out : ∀ y : E n, y ∉ ball x R → fderiv ℝ u y = 0 := by
    intro y hy
    have hnot : y ∉ tsupport u := fun hmem => hy (hR_sub hmem)
    have hev : u =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    rw [hev.fderiv_eq]
    exact fderiv_const_apply (0 : ℝ)
  -- Bound `‖fderiv ℝ u‖` on `closedBall x R` to prove integrability of `F`.
  have hcont_fd : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn
    hcont_fd.continuousOn
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  set M' : ℝ := max M 0
  have hF_int : Integrable F volume := by
    have hF_meas : Measurable F := by
      have h1 : Measurable (fun y : E n => fderiv ℝ u y (x - y)) := by
        have hc : Continuous (fun y : E n => fderiv ℝ u y (x - y)) :=
          hcont_fd.clm_apply (continuous_const.sub continuous_id)
        exact hc.measurable
      have heq : F = fun y => fderiv ℝ u y (x - y) / ‖x - y‖ ^ n := funext hF_eq
      rw [heq]
      exact h1.div (((measurable_const.sub measurable_id).norm).pow_const n)
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hbound : ∀ y : E n, ‖F y‖ₑ ≤
        (ball x R).indicator (fun y => ENNReal.ofReal M' *
          ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ)))) y := by
      intro y
      by_cases hy : y ∈ ball x R
      · rw [Set.indicator_of_mem hy, ← ENNReal.ofReal_mul hM0, Real.enorm_eq_ofReal_abs]
        apply ENNReal.ofReal_le_ofReal
        rw [hF_eq y, abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        by_cases hxy : ‖x - y‖ = 0
        · rw [hxy, zero_pow hn.ne', div_zero]
          exact mul_nonneg hM0 (Real.rpow_nonneg le_rfl _)
        · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
          have hM_le : ‖fderiv ℝ u y‖ ≤ M' :=
            (hM y (ball_subset_closedBall hy)).trans (le_max_left M 0)
          calc |fderiv ℝ u y (x - y)| / ‖x - y‖ ^ n
              ≤ (‖fderiv ℝ u y‖ * ‖x - y‖) / ‖x - y‖ ^ n := by
                gcongr
                exact (fderiv ℝ u y).le_opNorm (x - y)
            _ ≤ (M' * ‖x - y‖) / ‖x - y‖ ^ n := by gcongr
            _ = M' * ‖x - y‖ ^ (1 - (n : ℝ)) := by
                rw [Real.rpow_sub hpos, Real.rpow_one, Real.rpow_natCast]
                ring
      · rw [Set.indicator_of_notMem hy, hF_eq y, hfd_zero_out y hy]
        simp
    have hlint : ∫⁻ y : E n, ‖F y‖ₑ ≤
        ENNReal.ofReal M' * ∫⁻ y in ball x R, ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) := by
      calc ∫⁻ y : E n, ‖F y‖ₑ
          ≤ ∫⁻ y : E n, (ball x R).indicator (fun y => ENNReal.ofReal M' *
              ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ)))) y := lintegral_mono hbound
        _ = ∫⁻ y in ball x R, ENNReal.ofReal M' * ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) :=
            lintegral_indicator measurableSet_ball _
        _ = ENNReal.ofReal M' * ∫⁻ y in ball x R, ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    refine hlint.trans_lt ?_
    have ha : -(n : ℝ) < 1 - (n : ℝ) := by linarith
    have hpol := lintegral_ball_sub_norm_rpow hn ha x hR_pos
    have hsym : ∫⁻ y in ball x R, ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) =
        ∫⁻ y in ball x R, ENNReal.ofReal (‖y - x‖ ^ (1 - (n : ℝ))) :=
      lintegral_congr fun y => by rw [norm_sub_rev]
    rw [hsym, hpol]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  -- Compute `∫ y, F y` via polar coordinates around `x` and FTC along each ray.
  refine ⟨hF_int, ?_⟩
  have hpol_int := integral_polar_center hn x hF_int
  have hray : ∀ ω : sphere (0 : E n) 1,
      ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * F (x + r • (ω : E n)) = u x := by
    intro ω
    have hω_norm : ‖(ω : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
    have hfun : ∀ r ∈ Ioi (0 : ℝ),
        r ^ (n - 1) * F (x + r • (ω : E n)) = -fderiv ℝ u (x + r • (ω : E n)) ω.1 := by
      intro r hr
      have hr_pos : 0 < r := hr
      rw [hF_eq (x + r • (ω : E n))]
      have hsub : x - (x + r • (ω : E n)) = -(r • (ω : E n)) := by abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hr_pos.le, hω_norm, mul_one,
        map_neg, map_smul, smul_eq_mul]
      have hpow : r ^ n = r ^ (n - 1) * r := by
        conv_lhs => rw [show n = (n - 1) + 1 from (Nat.sub_add_cancel hn).symm, pow_succ]
      rw [hpow]
      field_simp [hr_pos.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hfun]
    -- Restrict the ray integral from `Ioi 0` to `Ioc 0 R` since `fderiv ℝ u = 0` outside `B(x, R)`.
    have hzero_ray : ∀ r : ℝ, r ∉ Ioc (0 : ℝ) R → r ∈ Ioi (0 : ℝ) →
        -fderiv ℝ u (x + r • (ω : E n)) ω.1 = 0 := by
      intro r hr_not hr_pos
      have hge : R ≤ r := (not_le.mp fun hle => hr_not ⟨hr_pos, hle⟩).le
      have hout : x + r • (ω : E n) ∉ ball x R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr_pos.out.le, hω_norm, mul_one, not_lt]
        exact hge
      rw [hfd_zero_out _ hout]
      simp
    have hIoi_eq_Ioc : ∫ r in Ioi (0 : ℝ), -fderiv ℝ u (x + r • (ω : E n)) ω.1 =
        ∫ r in Ioc (0 : ℝ) R, -fderiv ℝ u (x + r • (ω : E n)) ω.1 := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      congr 1
      ext r
      by_cases hr1 : r ∈ Ioc (0 : ℝ) R
      · rw [Set.indicator_of_mem hr1.1, Set.indicator_of_mem hr1]
      · rw [Set.indicator_of_notMem hr1]
        by_cases hr2 : r ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hr2]
          exact hzero_ray r hr1 hr2
        · rw [Set.indicator_of_notMem hr2]
    rw [hIoi_eq_Ioc, ← intervalIntegral.integral_of_le hR_pos.le]
    -- Apply FTC to `r ↦ -u (x + r • ω.1)` on `[0, R]`.
    have hderiv : ∀ r ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun s : ℝ => -u (x + s • (ω : E n)))
          (-fderiv ℝ u (x + r • (ω : E n)) ω.1) r := fun r _ => by
      have hline : HasDerivAt (fun s : ℝ => x + s • (ω : E n)) ω.1 r := by
        simpa using ((hasDerivAt_id r).smul_const (ω : E n)).const_add x
      exact ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r hline).neg
    have hcont : ContinuousOn (fun r : ℝ => -fderiv ℝ u (x + r • (ω : E n)) ω.1) (uIcc 0 R) := by
      have hc : Continuous (fun r : ℝ => -fderiv ℝ u (x + r • (ω : E n)) ω.1) :=
        (hcont_fd.comp (by fun_prop : Continuous fun r : ℝ => x + r • (ω : E n))).clm_apply
          continuous_const |>.neg
      exact hc.continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have hR_out : x + R • (ω : E n) ∉ ball x R := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hR_pos.le, hω_norm, mul_one, not_lt]
    rw [hu_zero_out _ hR_out]
    simp
  have hint_eq : ∫ y : E n, F y =
      ((n : ℝ) * volume.real (ball (0 : E n) 1)) * u x := by
    rw [hpol_int]
    simp_rw [hray]
    rw [integral_const, smul_eq_mul, Measure.toSphere_real_apply_univ, hdim]
  have hvol_pos : 0 < (n : ℝ) * volume.real (ball (0 : E n) 1) := by
    have hpos : 0 < volume (ball (0 : E n) 1) :=
      Metric.measure_ball_pos volume (0 : E n) zero_lt_one
    exact mul_pos hn_pos (ENNReal.toReal_pos hpos.ne' measure_ball_lt_top.ne)
  rw [hint_eq, one_div, inv_mul_cancel_left₀ hvol_pos.ne']

/-! ### Lemma 7.16: Potential estimate for `C¹` functions on convex bounded sets -/

/-- **Gilbarg–Trudinger, Lemma 7.16 (pp. 162–163).**
For `0 < n`, convex bounded measurable `Ω ⊆ ℝⁿ`, measurable `S ⊆ Ω` with `0 < volume S`,
`u` of class `C¹` on `Ω` with `IntegrableOn u S`, and every `x ∈ Ω`,
`‖u x - ⨍ y in S, u y‖ₑ` is bounded by
`ENNReal.ofReal ((diam Ω)^n / (n * |S|)) * ∫⁻ y in Ω, ENNReal.ofReal (‖x - y‖^(1-n)) * ‖Du y‖ₑ`,
and whenever `y ↦ ‖x - y‖^(1-n) * ‖fderiv ℝ u y‖` is integrable on `Ω`,
`|u x - ⨍ y in S, u y| ≤ ((diam Ω)^n / (n * |S|)) * ∫ y in Ω, ‖x - y‖^(1-n) * ‖Du y‖`. -/
theorem gt_convex_potential_estimate_c1 {n : ℕ} (hn : 0 < n)
    {Ω S : Set (E n)}
    (hΩ_conv : Convex ℝ Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    (hS_sub : S ⊆ Ω) (hS_meas : MeasurableSet S) (hS_pos : 0 < volume S)
    {u : E n → ℝ} (hu : ∀ z ∈ Ω, ContDiffAt ℝ 1 u z)
    (hu_int : IntegrableOn u S volume) {x : E n} (hx : x ∈ Ω) :
    ‖u x - ⨍ y in S, u y‖ₑ ≤
      ENNReal.ofReal ((Metric.diam Ω) ^ n / ((n : ℝ) * volume.real S)) *
        ∫⁻ y in Ω, ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) * ‖fderiv ℝ u y‖ₑ ∧
    (IntegrableOn (fun y => ‖x - y‖ ^ (1 - (n : ℝ)) * ‖fderiv ℝ u y‖) Ω volume →
      |u x - ⨍ y in S, u y| ≤
        ((Metric.diam Ω) ^ n / ((n : ℝ) * volume.real S)) *
          ∫ y in Ω, ‖x - y‖ ^ (1 - (n : ℝ)) * ‖fderiv ℝ u y‖) := by
  have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hΩ_fin : volume Ω ≠ ⊤ := hΩ_bdd.measure_lt_top.ne
  have hS_fin : volume S ≠ ⊤ := ((measure_mono hS_sub).trans_lt hΩ_fin.lt_top).ne
  have hS_real_pos : 0 < volume.real S := ENNReal.toReal_pos hS_pos.ne' hS_fin
  set d : ℝ := Metric.diam Ω
  have hd_pos : 0 < d := by
    rcases eq_or_lt_of_le (Metric.diam_nonneg (s := Ω)) with hd0 | hd_pos
    · exfalso
      have hsub_sing : Ω ⊆ {x} := fun y hy => by
        rw [Set.mem_singleton_iff, ← dist_eq_zero]
        exact le_antisymm ((Metric.dist_le_diam_of_mem hΩ_bdd hy hx).trans hd0.symm.le) dist_nonneg
      have hvol0 : volume S = 0 := measure_mono_null (hS_sub.trans hsub_sing) (measure_singleton x)
      exact hS_pos.ne' hvol0
    · exact hd_pos
  -- Step 1: Express `u x - ⨍_S u` as `(volume.real S)⁻¹ * ∫_S (u x - u y)`.
  have hdiff_eq : u x - ⨍ y in S, u y = (volume.real S)⁻¹ * ∫ y in S, (u x - u y) := by
    rw [setAverage_eq, smul_eq_mul,
      integral_sub (integrableOn_const hS_fin) hu_int, setIntegral_const, smul_eq_mul,
      mul_sub, inv_mul_cancel_left₀ hS_real_pos.ne']
  have hstep1 : ‖u x - ⨍ y in S, u y‖ₑ ≤
      ENNReal.ofReal (volume.real S)⁻¹ * ∫⁻ y in S, ‖u x - u y‖ₑ := by
    rw [hdiff_eq, enorm_mul, Real.enorm_eq_ofReal (inv_nonneg.mpr hS_real_pos.le)]
    exact mul_le_mul_of_nonneg_left (enorm_integral_le_lintegral_enorm _) zero_le
  -- Step 2: Ray bound `‖u x - u y‖ₑ ≤ ∫⁻_{r > 0} V(x + r • ω)` for `y ∈ S`.
  set V : E n → ℝ≥0∞ := Ω.indicator (fun z => ‖fderiv ℝ u z‖ₑ)
  have hV_meas : Measurable V := (measurable_fderiv ℝ u).enorm.indicator hΩ_meas
  have hray_bd : ∀ y ∈ S,
      ‖u x - u y‖ₑ ≤
        if y = x then 0
        else ∫⁻ r in Ioi (0 : ℝ), V (x + r • (‖y - x‖⁻¹ • (y - x))) := by
    intro y hy
    by_cases hyx : y = x
    · simp [hyx]
    rw [ite_eq_right_iff.mpr fun h => (hyx h).elim]
    set r₀ : ℝ := ‖y - x‖
    have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    set ω : E n := r₀⁻¹ • (y - x)
    have hω_norm : ‖ω‖ = 1 := by
      dsimp [ω]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀_pos.le),
        inv_mul_cancel₀ hr₀_pos.ne']
    have hseg_mem : ∀ r ∈ Icc (0 : ℝ) r₀, x + r • ω ∈ Ω := by
      intro r hr
      have ht : r / r₀ ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hr.1 hr₀_pos.le, (div_le_one hr₀_pos).mpr hr.2⟩
      have heq : x + r • ω = x + (r / r₀) • (y - x) := by
        dsimp [ω]
        rw [smul_smul, div_eq_mul_inv]
      rw [heq]
      simpa using hΩ_conv.add_smul_sub_mem hx (hS_sub hy) ht
    have hderiv : ∀ r ∈ uIcc (0 : ℝ) r₀,
        HasDerivAt (fun s : ℝ => u (x + s • ω)) (fderiv ℝ u (x + r • ω) ω) r := by
      intro r hr
      rw [uIcc_of_le hr₀_pos.le] at hr
      have hline : HasDerivAt (fun s : ℝ => x + s • ω) ω r := by
        simpa using ((hasDerivAt_id r).smul_const ω).const_add x
      exact ((hu _ (hseg_mem r hr)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r
        hline
    have hcont_fd : ContinuousOn (fderiv ℝ u) Ω :=
      fun z hz => ((hu z hz).continuousAt_fderiv one_ne_zero).continuousWithinAt
    have hcont_seg : ContinuousOn (fun r : ℝ => fderiv ℝ u (x + r • ω) ω) (uIcc 0 r₀) := by
      rw [uIcc_of_le hr₀_pos.le]
      have haff : Continuous (fun r : ℝ => x + r • ω) := by fun_prop
      exact (hcont_fd.comp haff.continuousOn hseg_mem).clm_apply continuousOn_const
    have hftc : u y - u x = ∫ r in (0 : ℝ)..r₀, fderiv ℝ u (x + r • ω) ω := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_seg.intervalIntegrable]
      have hy_eq : x + r₀ • ω = y := by
        dsimp [ω]
        rw [smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul, add_sub_cancel]
      rw [hy_eq, zero_smul, add_zero]
    calc ‖u x - u y‖ₑ = ‖u y - u x‖ₑ := by rw [← neg_sub, enorm_neg]
      _ = ‖∫ r in Ioc (0 : ℝ) r₀, fderiv ℝ u (x + r • ω) ω‖ₑ := by
          rw [hftc, intervalIntegral.integral_of_le hr₀_pos.le]
      _ ≤ ∫⁻ r in Ioc (0 : ℝ) r₀, ‖fderiv ℝ u (x + r • ω) ω‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ r in Ioc (0 : ℝ) r₀, V (x + r • ω) := by
          refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
          have hmem : x + r • ω ∈ Ω := hseg_mem r ⟨hr.1.le, hr.2⟩
          dsimp [V]
          rw [Set.indicator_of_mem hmem]
          calc ‖fderiv ℝ u (x + r • ω) ω‖ₑ
              ≤ ‖fderiv ℝ u (x + r • ω)‖ₑ * ‖ω‖ₑ :=
                (fderiv ℝ u (x + r • ω)).le_opENorm ω
            _ = ‖fderiv ℝ u (x + r • ω)‖ₑ := by
                rw [← ofReal_norm ω, hω_norm, ENNReal.ofReal_one, mul_one]
      _ ≤ ∫⁻ r in Ioi (0 : ℝ), V (x + r • ω) :=
          lintegral_mono_set (fun r hr => hr.1)
  -- Step 3: Integrate the ray bound over `S ⊆ closedBall x d` and switch to polar coordinates.
  set Ψ : E n → ℝ≥0∞ := fun y =>
    if y = x then 0 else ∫⁻ r in Ioi (0 : ℝ), V (x + r • (‖y - x‖⁻¹ • (y - x)))
  have hS_cb : S ⊆ closedBall x d := fun y hy =>
    Metric.dist_le_diam_of_mem hΩ_bdd (hS_sub hy) hx
  have hΨ_meas : Measurable Ψ := by
    have hV_prod : Measurable (fun p : E n × ℝ =>
        V (x + p.2 • (‖p.1 - x‖⁻¹ • (p.1 - x)))) := by
      refine hV_meas.comp ?_
      have h1 : Measurable (fun p : E n × ℝ => ‖p.1 - x‖⁻¹) :=
        ((measurable_fst.sub measurable_const).norm).inv
      have h2 : Measurable (fun p : E n × ℝ => p.1 - x) :=
        measurable_fst.sub measurable_const
      exact measurable_const.add (measurable_snd.smul (h1.smul h2))
    exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
      (hV_prod.lintegral_prod_right')
  have hstep2 : ∫⁻ y in S, ‖u x - u y‖ₑ ≤ ∫⁻ y in ball x d, Ψ y := by
    calc ∫⁻ y in S, ‖u x - u y‖ₑ
        ≤ ∫⁻ y in S, Ψ y := setLIntegral_mono' hS_meas hray_bd
      _ ≤ ∫⁻ y in closedBall x d, Ψ y := lintegral_mono_set hS_cb
      _ = ∫⁻ y in ball x d, Ψ y := (setLIntegral_congr (ball_ae_eq_closedBall hn x d)).symm
  -- Step 4: Evaluate `∫⁻_{ball x d} Ψ` via polar coordinates around `x`.
  have hstep3 : ∫⁻ y in ball x d, Ψ y =
      ENNReal.ofReal (d ^ n / (n : ℝ)) *
        ∫⁻ ω : sphere (0 : E n) 1, ∫⁻ r in Ioi (0 : ℝ), V (x + r • (ω : E n))
          ∂volume ∂volume.toSphere := by
    rw [← lintegral_indicator measurableSet_ball,
      lintegral_polar_center hn x (hΨ_meas.indicator measurableSet_ball)]
    have hinner : ∀ ω : sphere (0 : E n) 1,
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (n - 1)) *
            (ball x d).indicator Ψ (x + ρ • (ω : E n)) =
          ENNReal.ofReal (d ^ n / (n : ℝ)) *
            ∫⁻ r in Ioi (0 : ℝ), V (x + r • (ω : E n)) := by
      intro ω
      have hω_norm : ‖(ω : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
      have hrew : ∀ ρ ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (ρ ^ (n - 1)) * (ball x d).indicator Ψ (x + ρ • (ω : E n)) =
            (Iio d).indicator (fun ρ => ENNReal.ofReal (ρ ^ (n - 1))) ρ *
              ∫⁻ r in Ioi (0 : ℝ), V (x + r • (ω : E n)) := by
        intro ρ hρ
        have hρ0 : 0 < ρ := hρ
        have hdist : dist (x + ρ • (ω : E n)) x = ρ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hρ0.le, hω_norm, mul_one]
        by_cases hρd : ρ < d
        · have hmem : x + ρ • (ω : E n) ∈ ball x d := by rwa [mem_ball, hdist]
          have hne : x + ρ • (ω : E n) ≠ x := by
            intro heq
            have : ρ = 0 := by simpa [heq] using hdist.symm
            linarith
          have hdir : ‖(x + ρ • (ω : E n)) - x‖⁻¹ • ((x + ρ • (ω : E n)) - x) = (ω : E n) := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ0.le, hω_norm, mul_one,
              smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul]
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (mem_Iio.mpr hρd)]
          simp only [Ψ, ite_eq_right_iff.mpr fun h => (hne h).elim, hdir]
        · have hnot : x + ρ • (ω : E n) ∉ ball x d := by rwa [mem_ball, hdist]
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem (show ρ ∉ Iio d from hρd),
            mul_zero, zero_mul]
      have hm_ind : Measurable ((Iio d).indicator (fun ρ : ℝ => ENNReal.ofReal (ρ ^ (n - 1)))) :=
        ((measurable_id.pow_const (n - 1)).ennreal_ofReal).indicator measurableSet_Iio
      rw [setLIntegral_congr_fun measurableSet_Ioi hrew,
        lintegral_mul_const _ hm_ind,
        lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Set.inter_comm (Iio d) (Ioi 0), Ioi_inter_Iio]
      congr 1
      have hint_pow : IntegrableOn (fun ρ : ℝ => ρ ^ (n - 1)) (Ioo 0 d) volume := by
        rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hd_pos.le).mp
          ((continuous_pow (n - 1)).intervalIntegrable 0 d)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_pow
        (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ => pow_nonneg hρ.1.le _),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd_pos.le,
        integral_pow]
      have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel hn
      rw [hsucc, zero_pow hn.ne', sub_zero, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
    simp_rw [hinner]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- Step 5: Convert `∫⁻ ω, ∫⁻ r, V(x + r • ω)` back to `∫⁻_{Ω} ‖x - y‖^(1-n) * ‖fderiv ℝ u y‖ₑ`.
  have hstep4 :
      ∫⁻ ω : sphere (0 : E n) 1, ∫⁻ r in Ioi (0 : ℝ), V (x + r • (ω : E n))
          ∂volume ∂volume.toSphere =
        ∫⁻ y in Ω, ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) * ‖fderiv ℝ u y‖ₑ := by
    have hg_meas : Measurable (fun y : E n =>
        ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) * V y) :=
      (((measurable_const.sub measurable_id).norm.pow_const _).ennreal_ofReal).mul hV_meas
    have hpol := lintegral_polar_center hn x hg_meas
    have hrew_pol : ∫⁻ ω : sphere (0 : E n) 1,
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
            (ENNReal.ofReal (‖x - (x + r • (ω : E n))‖ ^ (1 - (n : ℝ))) *
              V (x + r • (ω : E n))) ∂volume ∂volume.toSphere =
        ∫⁻ ω : sphere (0 : E n) 1, ∫⁻ r in Ioi (0 : ℝ), V (x + r • (ω : E n))
          ∂volume ∂volume.toSphere := by
      refine lintegral_congr fun ω => ?_
      have hω_norm : ‖(ω : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr0 : 0 < r := hr
      have hnorm : ‖x - (x + r • (ω : E n))‖ = r := by
        rw [show x - (x + r • (ω : E n)) = -(r • (ω : E n)) by abel,
          norm_neg, norm_smul, Real.norm_of_nonneg hr0.le, hω_norm, mul_one]
      rw [hnorm, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
      have hcancel : r ^ (n - 1) * r ^ (1 - (n : ℝ)) = 1 := by
        rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr0,
          Nat.cast_sub hn, Nat.cast_one]
        have : ((n : ℝ) - 1) + (1 - (n : ℝ)) = 0 := by ring
        rw [this, Real.rpow_zero]
      rw [hcancel, ENNReal.ofReal_one, one_mul]
    rw [← hrew_pol, ← hpol]
    have hind : (fun y : E n => ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) * V y) =
        Ω.indicator (fun y => ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) * ‖fderiv ℝ u y‖ₑ) := by
      ext y
      by_cases hy : y ∈ Ω <;> simp [V, hy]
    rw [hind, lintegral_indicator hΩ_meas]
  -- Combine Steps 1–5
  have hmain : ‖u x - ⨍ y in S, u y‖ₑ ≤
      ENNReal.ofReal (d ^ n / ((n : ℝ) * volume.real S)) *
        ∫⁻ y in Ω, ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) * ‖fderiv ℝ u y‖ₑ := by
    calc ‖u x - ⨍ y in S, u y‖ₑ
        ≤ ENNReal.ofReal (volume.real S)⁻¹ * ∫⁻ y in S, ‖u x - u y‖ₑ := hstep1
      _ ≤ ENNReal.ofReal (volume.real S)⁻¹ * ∫⁻ y in ball x d, Ψ y :=
          mul_le_mul_of_nonneg_left hstep2 zero_le
      _ = ENNReal.ofReal (volume.real S)⁻¹ * (ENNReal.ofReal (d ^ n / (n : ℝ)) *
            ∫⁻ y in Ω, ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) * ‖fderiv ℝ u y‖ₑ) := by
          rw [hstep3, hstep4]
      _ = ENNReal.ofReal (d ^ n / ((n : ℝ) * volume.real S)) *
            ∫⁻ y in Ω, ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) * ‖fderiv ℝ u y‖ₑ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hS_real_pos.le)]
          congr 2
          field_simp [hn_pos.ne', hS_real_pos.ne']
  refine ⟨hmain, fun hint => ?_⟩
  have hnonneg : 0 ≤ (d ^ n / ((n : ℝ) * volume.real S)) *
      ∫ y in Ω, ‖x - y‖ ^ (1 - (n : ℝ)) * ‖fderiv ℝ u y‖ := by
    refine mul_nonneg (by positivity) ?_
    exact setIntegral_nonneg hΩ_meas fun y _ =>
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have hrew : ∫⁻ y in Ω, ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) * ‖fderiv ℝ u y‖ₑ =
      ENNReal.ofReal (∫ y in Ω, ‖x - y‖ ^ (1 - (n : ℝ)) * ‖fderiv ℝ u y‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun y =>
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _), ofReal_norm]
  rw [hrew, ← ENNReal.ofReal_mul (by positivity), Real.enorm_eq_ofReal_abs,
    ENNReal.ofReal_le_ofReal_iff hnonneg] at hmain
  exact hmain

/-! ### Theorem 7.19: Morrey oscillation estimate for `C¹` functions -/

/-- Half-radius oscillation estimate: if `ball z (2 * r) ⊆ Ω`, then `u` oscillates by at most
`C₁ * K * r ^ α` on `ball z r`. -/
private lemma morrey_oscillation_half_ball {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Ω : Set (E n)} {u : E n → ℝ} (hu : ∀ w ∈ Ω, ContDiffAt ℝ 1 u w)
    {K : ℝ} (hK : 0 ≤ K)
    (hmorrey : ∀ (w : E n) {ρ : ℝ}, 0 < ρ → ball w ρ ⊆ Ω →
      ∫⁻ y in ball w ρ, ‖fderiv ℝ u y‖ₑ ≤ ENNReal.ofReal (K * ρ ^ ((n : ℝ) - 1 + α)))
    {z : E n} {r : ℝ} (hr : 0 < r) (h2r : ball z (2 * r) ⊆ Ω) :
    let ω : ℝ := volume.real (ball (0 : E n) 1)
    let C1 : ℝ := 2 * ((2 : ℝ) ^ n / ((n : ℝ) * ω)) *
      (((n : ℝ) - 1 + α) / α) * (2 : ℝ) ^ α * (2 : ℝ) ^ ((n : ℝ) - 1 + α)
    ∀ x ∈ ball z r, ∀ y ∈ ball z r, |u x - u y| ≤ C1 * K * r ^ α := by
  intro ω C1 x hx y hy
  have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E n) zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hsub_Ω : ball z r ⊆ Ω := (ball_subset_ball (by linarith)).trans h2r
  have hcb_Ω : closedBall z r ⊆ Ω := (closedBall_subset_ball (by linarith)).trans h2r
  have hu_cont : ContinuousOn u (closedBall z r) :=
    fun w hw => (hu w (hcb_Ω hw)).continuousAt.continuousWithinAt
  have hu_int : IntegrableOn u (ball z r) volume :=
    (hu_cont.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  -- Verify the Morrey condition on `ball z r` with constant `K' = 2 ^ (n - 1 + α) * K`.
  set K' : ℝ := (2 : ℝ) ^ ((n : ℝ) - 1 + α) * K
  have hK' : 0 ≤ K' := by positivity
  have hexp_pos : 0 < (n : ℝ) - 1 + α := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmorrey_ball : ∀ (w : E n) {ρ : ℝ}, 0 < ρ →
      ∫⁻ v in ball z r ∩ ball w ρ, ‖‖fderiv ℝ u v‖‖ₑ ≤
        ENNReal.ofReal (K' * ρ ^ ((n : ℝ) * (1 - (1 - α) / (n : ℝ)))) := by
    intro w ρ hρ
    have hexp_eq : (n : ℝ) * (1 - (1 - α) / (n : ℝ)) = (n : ℝ) - 1 + α := by
      field_simp [hn_pos.ne']
      ring
    rw [hexp_eq]
    have hnorm_eq : (fun v : E n => ‖‖fderiv ℝ u v‖‖ₑ) = fun v => ‖fderiv ℝ u v‖ₑ := by
      ext v
      simp
    rw [hnorm_eq]
    by_cases hρ_le : ρ ≤ r / 2
    · by_cases hne : (ball z r ∩ ball w ρ).Nonempty
      · obtain ⟨p, hpz, hpw⟩ := hne
        have hball_sub : ball w ρ ⊆ Ω := by
          refine Subset.trans (fun q hq => ?_) h2r
          rw [mem_ball] at hpz hpw hq ⊢
          linarith [dist_triangle q w z, dist_triangle w p z, dist_comm w p]
        calc ∫⁻ v in ball z r ∩ ball w ρ, ‖fderiv ℝ u v‖ₑ
            ≤ ∫⁻ v in ball w ρ, ‖fderiv ℝ u v‖ₑ := lintegral_mono_set Set.inter_subset_right
          _ ≤ ENNReal.ofReal (K * ρ ^ ((n : ℝ) - 1 + α)) := hmorrey w hρ hball_sub
          _ ≤ ENNReal.ofReal (K' * ρ ^ ((n : ℝ) - 1 + α)) := by
              apply ENNReal.ofReal_le_ofReal
              have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - 1 + α) :=
                Real.one_le_rpow (by norm_num) hexp_pos.le
              dsimp [K']
              have hKle : K ≤ (2 : ℝ) ^ ((n : ℝ) - 1 + α) * K :=
                le_mul_of_one_le_left hK h2ge1
              exact mul_le_mul_of_nonneg_right hKle (Real.rpow_nonneg hρ.le _)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Measure.restrict_empty, lintegral_zero_measure]
        exact zero_le
    · have hρ_gt : r / 2 < ρ := not_le.mp hρ_le
      calc ∫⁻ v in ball z r ∩ ball w ρ, ‖fderiv ℝ u v‖ₑ
          ≤ ∫⁻ v in ball z r, ‖fderiv ℝ u v‖ₑ := lintegral_mono_set Set.inter_subset_left
        _ ≤ ENNReal.ofReal (K * r ^ ((n : ℝ) - 1 + α)) := hmorrey z hr hsub_Ω
        _ ≤ ENNReal.ofReal (K' * ρ ^ ((n : ℝ) - 1 + α)) := by
            apply ENNReal.ofReal_le_ofReal
            have hr_eq : r = 2 * (r / 2) := by ring
            rw [hr_eq, Real.mul_rpow (by norm_num) (by linarith)]
            dsimp [K']
            rw [show K * ((2 : ℝ) ^ ((n : ℝ) - 1 + α) * (r / 2) ^ ((n : ℝ) - 1 + α)) =
                ((2 : ℝ) ^ ((n : ℝ) - 1 + α) * K) * (r / 2) ^ ((n : ℝ) - 1 + α) by ring]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by linarith) hρ_gt.le hexp_pos.le) (by positivity)
  -- Apply Lemma 7.18 (`gt_rieszPotential_morrey_bound`) to `f = ‖fderiv ℝ u ·‖` on `ball z r`.
  have hμ0 : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hμ1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have hδ0 : 0 ≤ (1 - α) / (n : ℝ) := div_nonneg (by linarith) hn_pos.le
  have hδμ : (1 - α) / (n : ℝ) < (n : ℝ)⁻¹ := by
    rw [inv_eq_one_div]
    exact div_lt_div_of_pos_right (by linarith) hn_pos
  have hfd_meas : AEStronglyMeasurable (fun w => ‖fderiv ℝ u w‖) (volume.restrict (ball z r)) :=
    (measurable_fderiv ℝ u).norm.aestronglyMeasurable
  have hmorrey_pt := gt_rieszPotential_morrey_bound hn hμ0 hμ1 hδ0 hδμ hK'
    measurableSet_ball isBounded_ball hfd_meas hmorrey_ball
  -- Combine with Lemma 7.16 (`gt_convex_potential_estimate_c1`) at any `w ∈ ball z r`.
  have hpt_avg : ∀ w ∈ ball z r,
      |u w - ⨍ v in ball z r, u v| ≤ (C1 / 2) * K * r ^ α := by
    intro w hw
    have hexp_ker : (n : ℝ) * ((n : ℝ)⁻¹ - 1) = 1 - (n : ℝ) := by
      field_simp [hn_pos.ne']
    have hexp_α : (n : ℝ) * ((n : ℝ)⁻¹ - (1 - α) / (n : ℝ)) = α := by
      field_simp [hn_pos.ne']
      ring
    have hcoeff_eq : (1 - (1 - α) / (n : ℝ)) / ((n : ℝ)⁻¹ - (1 - α) / (n : ℝ)) =
        ((n : ℝ) - 1 + α) / α := by
      field_simp [hn_pos.ne', hα0.ne']
      ring
    have ⟨hint_w, hpot_w⟩ := hmorrey_pt w hw
    rw [hexp_ker] at hint_w
    rw [rieszPotential, hexp_ker, hexp_α, hcoeff_eq] at hpot_w
    have h16 := (gt_convex_potential_estimate_c1 hn (convex_ball z r) isBounded_ball
      measurableSet_ball Subset.rfl measurableSet_ball
      (Metric.measure_ball_pos volume z hr) (fun v hv => hu v (hsub_Ω hv)) hu_int hw).2 hint_w
    have hpot_nonneg : 0 ≤ ∫ v in ball z r, ‖w - v‖ ^ (1 - (n : ℝ)) * ‖fderiv ℝ u v‖ :=
      setIntegral_nonneg measurableSet_ball fun v _ =>
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)
    rw [abs_of_nonneg hpot_nonneg] at hpot_w
    have hdiam_le : Metric.diam (ball z r) ≤ 2 * r := Metric.diam_ball hr.le
    have hvol_ball : volume.real (ball z r) = r ^ n * ω := by
      have hdim : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
      rw [Measure.real, Measure.addHaar_ball volume z hr.le, hdim,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
      rfl
    have hgeom : (Metric.diam (ball z r)) ^ n / ((n : ℝ) * volume.real (ball z r)) ≤
        (2 : ℝ) ^ n / ((n : ℝ) * ω) := by
      rw [hvol_ball]
      calc (Metric.diam (ball z r)) ^ n / ((n : ℝ) * (r ^ n * ω))
          ≤ (2 * r) ^ n / ((n : ℝ) * (r ^ n * ω)) := by
            gcongr
        _ = (2 : ℝ) ^ n / ((n : ℝ) * ω) := by
            rw [mul_pow]
            field_simp [hn_pos.ne', hω_pos.ne', (pow_pos hr n).ne']
    have hdiam_rpow : (Metric.diam (ball z r)) ^ α ≤ (2 : ℝ) ^ α * r ^ α := by
      rw [← Real.mul_rpow (by norm_num) hr.le]
      exact Real.rpow_le_rpow Metric.diam_nonneg hdiam_le hα0.le
    calc |u w - ⨍ v in ball z r, u v|
        ≤ ((Metric.diam (ball z r)) ^ n / ((n : ℝ) * volume.real (ball z r))) *
            ∫ v in ball z r, ‖w - v‖ ^ (1 - (n : ℝ)) * ‖fderiv ℝ u v‖ := h16
      _ ≤ ((2 : ℝ) ^ n / ((n : ℝ) * ω)) *
            ((((n : ℝ) - 1 + α) / α) * (Metric.diam (ball z r)) ^ α * K') := by
          exact mul_le_mul hgeom hpot_w hpot_nonneg (by positivity)
      _ ≤ ((2 : ℝ) ^ n / ((n : ℝ) * ω)) *
            ((((n : ℝ) - 1 + α) / α) * ((2 : ℝ) ^ α * r ^ α) * K') := by
          gcongr
      _ = (C1 / 2) * K * r ^ α := by
          dsimp [C1, K']
          ring
  calc |u x - u y|
      = |(u x - ⨍ v in ball z r, u v) - (u y - ⨍ v in ball z r, u v)| := by ring_nf
    _ ≤ |u x - ⨍ v in ball z r, u v| + |u y - ⨍ v in ball z r, u v| := abs_sub _ _
    _ ≤ (C1 / 2) * K * r ^ α + (C1 / 2) * K * r ^ α :=
        add_le_add (hpt_avg x hx) (hpt_avg y hy)
    _ = C1 * K * r ^ α := by ring

/-- **Gilbarg–Trudinger, Theorem 7.19 (p. 165).**
For `0 < n` and `0 < α ≤ 1`, there exists `C > 0` depending only on `n` and `α` such that
for every open `Ω ⊆ ℝⁿ`, every `u` of class `C¹` on `Ω`, and `K ≥ 0` satisfying
`∫_{B(z, r)} ‖Du‖ ≤ K r^{n - 1 + α}` for all balls `B(z, r) ⊆ Ω` (`0 < r`), every ball
`B(x₀, R) ⊆ Ω` (`0 < R`) and all `x, y ∈ B(x₀, R)` satisfy `|u x - u y| ≤ C * K * R ^ α`. -/
theorem gt_morrey_oscillation_c1 {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (E n)} (_hΩ : IsOpen Ω)
        {u : E n → ℝ} (_hu : ∀ z ∈ Ω, ContDiffAt ℝ 1 u z)
        {K : ℝ} (_hK : 0 ≤ K)
        (_hmorrey : ∀ (z : E n) {r : ℝ}, 0 < r → ball z r ⊆ Ω →
          ∫⁻ y in ball z r, ‖fderiv ℝ u y‖ₑ ≤ ENNReal.ofReal (K * r ^ ((n : ℝ) - 1 + α)))
        {x₀ : E n} {R : ℝ} (_hR : 0 < R) (_hball : ball x₀ R ⊆ Ω),
        ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, |u x - u y| ≤ C * K * R ^ α := by
  have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set ω : ℝ := volume.real (ball (0 : E n) 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E n) zero_lt_one).ne'
      measure_ball_lt_top.ne
  set C1 : ℝ := 2 * ((2 : ℝ) ^ n / ((n : ℝ) * ω)) *
    (((n : ℝ) - 1 + α) / α) * (2 : ℝ) ^ α * (2 : ℝ) ^ ((n : ℝ) - 1 + α)
  have hC1_pos : 0 < C1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : 0 < (n : ℝ) - 1 + α := by linarith
    positivity
  set q : ℝ := (2 : ℝ)⁻¹ ^ α
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) α
  have hq_lt1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα0
  set C : ℝ := 2 * (C1 * (q / (1 - q)))
  have hC_pos : 0 < C := by
    have : 0 < 1 - q := sub_pos.mpr hq_lt1
    positivity
  refine ⟨C, hC_pos, ?_⟩
  intro Ω _hΩ u hu K hK hmorrey x₀ R hR hball x hx y hy
  -- Telescope from `x₀` to any `w ∈ ball x₀ R` along a geometric chain of interior balls.
  have hcenter : ∀ w ∈ ball x₀ R, |u w - u x₀| ≤ (C1 * (q / (1 - q))) * K * R ^ α := by
    intro w hw
    have hw_norm : ‖w - x₀‖ < R := by rwa [mem_ball, dist_eq_norm] at hw
    let c : ℕ → E n := fun k => x₀ + (1 - (2 : ℝ)⁻¹ ^ k) • (w - x₀)
    let r : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ (k + 1) * R
    have hc0 : c 0 = x₀ := by simp [c]
    have hr_pos : ∀ k, 0 < r k := fun k => by positivity
    have hball_k : ∀ k, ball (c k) (2 * r k) ⊆ Ω := by
      intro k
      refine Subset.trans (fun v hv => ?_) hball
      rw [mem_ball, dist_eq_norm] at hv ⊢
      have h1 : ‖c k - x₀‖ = (1 - (2 : ℝ)⁻¹ ^ k) * ‖w - x₀‖ := by
        dsimp [c]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr
          (pow_le_one₀ (by norm_num) (by norm_num)))]
      have h2r_eq : 2 * r k = (2 : ℝ)⁻¹ ^ k * R := by
        dsimp [r]
        rw [pow_succ]
        ring
      calc ‖v - x₀‖ = ‖(v - c k) + (c k - x₀)‖ := by abel_nf
        _ ≤ ‖v - c k‖ + ‖c k - x₀‖ := norm_add_le _ _
        _ < 2 * r k + (1 - (2 : ℝ)⁻¹ ^ k) * ‖w - x₀‖ := by rw [h1]; linarith
        _ ≤ (2 : ℝ)⁻¹ ^ k * R + (1 - (2 : ℝ)⁻¹ ^ k) * R := by
            rw [h2r_eq]
            gcongr
            exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
        _ = R := by ring
    have hstep : ∀ k : ℕ, |u (c (k + 1)) - u (c k)| ≤ C1 * K * R ^ α * q ^ (k + 1) := by
      intro k
      have hck_mem : c k ∈ ball (c k) (r k) := mem_ball_self (hr_pos k)
      have hck1_mem : c (k + 1) ∈ ball (c k) (r k) := by
        rw [mem_ball, dist_eq_norm]
        have hdiff : c (k + 1) - c k = ((2 : ℝ)⁻¹ ^ (k + 1)) • (w - x₀) := by
          dsimp [c]
          rw [add_sub_add_left_eq_sub, ← sub_smul]
          congr 1
          rw [pow_succ]
          ring
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
        dsimp [r]
        exact mul_lt_mul_of_pos_left hw_norm (by positivity)
      have hosc := morrey_oscillation_half_ball hn hα0 hα1 hu hK hmorrey (hr_pos k) (hball_k k)
        (c (k + 1)) hck1_mem (c k) hck_mem
      refine hosc.trans_eq ?_
      dsimp [r, q]
      rw [Real.mul_rpow (by positivity) hR.le, ← Real.rpow_natCast ((2 : ℝ)⁻¹) (k + 1),
        ← Real.rpow_mul (by norm_num), mul_comm ((k + 1 : ℕ) : ℝ) α,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
      ring
    have hpartial : ∀ m : ℕ, |u (c m) - u x₀| ≤ (C1 * (q / (1 - q))) * K * R ^ α := by
      intro m
      have htri : |u (c m) - u x₀| ≤ ∑ k ∈ Finset.range m, |u (c (k + 1)) - u (c k)| := by
        induction m with
        | zero => simp [hc0]
        | succ m ih =>
          rw [Finset.sum_range_succ]
          calc |u (c (m + 1)) - u x₀|
              = |(u (c m) - u x₀) + (u (c (m + 1)) - u (c m))| := by ring_nf
            _ ≤ |u (c m) - u x₀| + |u (c (m + 1)) - u (c m)| := abs_add_le _ _
            _ ≤ (∑ k ∈ Finset.range m, |u (c (k + 1)) - u (c k)|) +
                |u (c (m + 1)) - u (c m)| := by gcongr
      have hgeom : ∑ k ∈ Finset.range m, q ^ (k + 1) ≤ q / (1 - q) := by
        have hsum : ∑ k ∈ Finset.range m, q ^ (k + 1) = q * ∑ k ∈ Finset.range m, q ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
        rw [hsum, geom_sum_eq hq_lt1.ne]
        have h1q : 0 < 1 - q := sub_pos.mpr hq_lt1
        have hnum : 1 - q ^ m ≤ 1 := sub_le_self 1 (pow_nonneg hq_pos.le m)
        rw [show (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) by
          field_simp [h1q.ne', (sub_ne_zero.mpr hq_lt1.ne)]; ring,
          mul_div_assoc']
        exact div_le_div_of_nonneg_right
          (by nlinarith [pow_nonneg hq_pos.le m]) h1q.le
      calc |u (c m) - u x₀|
          ≤ ∑ k ∈ Finset.range m, |u (c (k + 1)) - u (c k)| := htri
        _ ≤ ∑ k ∈ Finset.range m, C1 * K * R ^ α * q ^ (k + 1) :=
            Finset.sum_le_sum fun k _ => hstep k
        _ = C1 * K * R ^ α * ∑ k ∈ Finset.range m, q ^ (k + 1) := (Finset.mul_sum _ _ _).symm
        _ ≤ C1 * K * R ^ α * (q / (1 - q)) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = (C1 * (q / (1 - q))) * K * R ^ α := by ring
    -- Pass to the limit `m → ∞` using continuity of `u` at `w ∈ ball x₀ R ⊆ Ω`.
    have hc_tend : Tendsto c atTop (𝓝 w) := by
      have hpow0 : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h1 : Tendsto (fun k : ℕ => 1 - (2 : ℝ)⁻¹ ^ k) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hpow0
      have h2 : Tendsto c atTop (𝓝 (x₀ + (1 - 0 : ℝ) • (w - x₀))) :=
        tendsto_const_nhds.add (h1.smul_const (w - x₀))
      simpa using h2
    have hu_tend : Tendsto (fun m => |u (c m) - u x₀|) atTop (𝓝 |u w - u x₀|) :=
      ((hu w (hball hw)).continuousAt.tendsto.comp hc_tend |>.sub tendsto_const_nhds).abs
    exact le_of_tendsto hu_tend (Eventually.of_forall hpartial)
  calc |u x - u y|
      = |(u x - u x₀) - (u y - u x₀)| := by ring_nf
    _ ≤ |u x - u x₀| + |u y - u x₀| := abs_sub _ _
    _ ≤ (C1 * (q / (1 - q))) * K * R ^ α + (C1 * (q / (1 - q))) * K * R ^ α :=
        add_le_add (hcenter x hx) (hcenter y hy)
    _ = C * K * R ^ α := by dsimp [C]; ring

end AnalysisBase.Sobolev
