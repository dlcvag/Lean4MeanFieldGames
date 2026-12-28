/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Polar coordinates on `ℝⁿ`

This file formalizes Theorem 3.12 (printed p. 140) of Lawrence C. Evans and Ronald F. Gariepy,
*Measure Theory and Fine Properties of Functions* (revised edition, 2015): integration in polar
coordinates on `ℝⁿ` (`n ≥ 1`) and the almost-everywhere radial derivative of integrals over balls
`B(0, r)`.

Because Mathlib does not yet identify `MeasureTheory.Measure.toSphere` with `(n - 1)`-dimensional
Hausdorff measure on spheres, the inner spherical integral is stated with Mathlib's scaled sphere
measure `r ^ (n - 1) * ∫ u : sphere 0 1, g (r • u) ∂volume.toSphere`, assembled from
`MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd`, Fubini's theorem, and the
Lebesgue differentiation theorem (`LocallyIntegrable.ae_hasDerivAt_integral`).

## Main declarations

* `AnalysisBase.Lp.polar_coordinates_integral`: Evans–Gariepy Theorem 3.12 (integral formula,
  printed p. 140).
* `AnalysisBase.Lp.polar_coordinates_ball_ae_deriv`: Evans–Gariepy Theorem 3.12 (a.e. radial
  derivative of ball integrals, printed p. 140).
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace AnalysisBase.Lp

section Helpers

private lemma integrable_polar_prod {n : ℕ} [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Integrable g volume) :
    Integrable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ) =>
        g (p.2.1 • (p.1 : EuclideanSpace ℝ (Fin n))))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
        (Measure.volumeIoiPow (n - 1))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      simp [NeZero.pos n]
    exact Module.nontrivial_of_finrank_pos hpos
  have hmp :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  rw [hdim] at hmp
  have hhg : Integrable (g ∘ (Subtype.val : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) → _))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).comap Subtype.val) := by
    rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hg.integrableOn
  have hcomp := (hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)
    (g := fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ) =>
      g (p.2.1 • (p.1 : EuclideanSpace ℝ (Fin n))))).mp
  refine hcomp ?_
  convert hhg using 1
  ext x
  simp [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
    smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr x.2)]

private lemma integrableOn_polar_radial {n : ℕ} [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Integrable g volume) :
    IntegrableOn
      (fun r : ℝ =>
        r ^ (n - 1) *
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            g (r • (u : EuclideanSpace ℝ (Fin n))) ∂(volume.toSphere))
      (Ioi (0 : ℝ)) volume := by
  have hprod := integrable_polar_prod hg
  have hright : Integrable
      (fun r : Ioi (0 : ℝ) =>
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          g (r.1 • (u : EuclideanSpace ℝ (Fin n))) ∂(volume.toSphere))
      (Measure.volumeIoiPow (n - 1)) := hprod.integral_prod_right
  rw [Measure.volumeIoiPow] at hright
  have hmeas : Measurable (fun x : Ioi (0 : ℝ) => ENNReal.ofReal (x.1 ^ (n - 1))) :=
    (measurable_subtype_coe.pow_const (n - 1)).ennreal_ofReal
  have hsmul := (integrable_withDensity_iff_integrable_smul' hmeas (by simp)).mp hright
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
  refine hsmul.congr (Eventually.of_forall fun r => ?_)
  simp only [ENNReal.toReal_ofReal (pow_nonneg r.2.le _), smul_eq_mul, Function.comp_apply]

end Helpers

/-- **Evans–Gariepy Theorem 3.12 (printed p. 140): Polar coordinates integration formula.**

For `n ≥ 1` and any integrable function `g : EuclideanSpace ℝ (Fin n) → ℝ`,
`∫ x, g x = ∫ r in Ioi 0, r ^ (n - 1) * ∫ u : sphere 0 1, g (r • u) ∂volume.toSphere`.

Stated with Mathlib's scaled sphere measure `volume.toSphere`, which agrees with `(n - 1)`-
dimensional Hausdorff measure on spheres. -/
theorem polar_coordinates_integral {n : ℕ} [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Integrable g volume) :
    ∫ x, g x =
      ∫ r in Ioi (0 : ℝ),
        r ^ (n - 1) *
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            g (r • (u : EuclideanSpace ℝ (Fin n))) ∂(volume.toSphere) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      simp [NeZero.pos n]
    exact Module.nontrivial_of_finrank_pos hpos
  have hmp :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  rw [hdim] at hmp
  have hprod := integrable_polar_prod hg
  calc ∫ x, g x
      = ∫ x : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _), g x.1
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).comap Subtype.val) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl g, restrict_compl_singleton]
    _ = ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ),
          g (p.2.1 • (p.1 : EuclideanSpace ℝ (Fin n)))
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
            (Measure.volumeIoiPow (n - 1))) := by
        have hcomp := hmp.integral_comp (Homeomorph.measurableEmbedding _)
          (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ) =>
            g (p.2.1 • (p.1 : EuclideanSpace ℝ (Fin n))))
        rw [← hcomp]
        congr 1
        ext x
        simp [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
          smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr x.2)]
    _ = ∫ r : Ioi (0 : ℝ),
          (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            g (r.1 • (u : EuclideanSpace ℝ (Fin n))) ∂(volume.toSphere))
          ∂(Measure.volumeIoiPow (n - 1)) :=
        integral_prod_symm _ hprod
    _ = ∫ r in Ioi (0 : ℝ),
          r ^ (n - 1) *
            ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              g (r • (u : EuclideanSpace ℝ (Fin n))) ∂(volume.toSphere) := by
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul
          ((measurable_subtype_coe.pow_const (n - 1)).real_toNNReal),
          integral_subtype_comap measurableSet_Ioi
            (fun r : ℝ =>
              Real.toNNReal (r ^ (n - 1)) •
                ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
                  g (r • (u : EuclideanSpace ℝ (Fin n))) ∂(volume.toSphere))]
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (pow_nonneg hr.out.le _)]

/-- **Evans–Gariepy Theorem 3.12 (printed p. 140): Radial derivative of ball integrals.**

For `n ≥ 1` and any integrable function `g : EuclideanSpace ℝ (Fin n) → ℝ`, for almost every
`r > 0`, the map `s ↦ ∫ x in ball 0 s, g x` has derivative
`r ^ (n - 1) * ∫ u : sphere 0 1, g (r • u) ∂volume.toSphere` at `r`. -/
theorem polar_coordinates_ball_ae_deriv {n : ℕ} [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Integrable g volume) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      HasDerivAt (fun s => ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, g x)
        (r ^ (n - 1) *
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            g (r • (u : EuclideanSpace ℝ (Fin n))) ∂(volume.toSphere)) r := by
  let F : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun r =>
    r ^ (n - 1) *
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g (r • (u : EuclideanSpace ℝ (Fin n))) ∂(volume.toSphere)
  have hF_int : Integrable F volume :=
    (integrableOn_polar_radial hg).integrable_indicator measurableSet_Ioi
  have hball_eq : ∀ s : ℝ, 0 < s →
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, g x) = ∫ t in (0 : ℝ)..s, F t := by
    intro s hs
    rw [← integral_indicator measurableSet_ball,
      polar_coordinates_integral (hg.indicator measurableSet_ball),
      intervalIntegral.integral_of_le hs.le,
      ← integral_Ioc_eq_integral_Ioo.symm]
    rw [← integral_indicator measurableSet_Ioo,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
        (f := (Ioo (0 : ℝ) s).indicator F)
        (fun r hr => indicator_of_notMem (fun h : r ∈ Ioo (0 : ℝ) s => hr h.1) F)]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr_pos : 0 < r := hr
    by_cases hrs : r < s
    · have hmem : r ∈ Ioo (0 : ℝ) s := ⟨hr_pos, hrs⟩
      rw [indicator_of_mem hmem]
      simp only [F, indicator_of_mem hr]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      have hball : r • (u : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 s := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos,
          mem_sphere_zero_iff_norm.mp u.2, mul_one]
        exact hrs
      exact indicator_of_mem hball g
    · have hnot : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          r • (u : EuclideanSpace ℝ (Fin n)) ∉ Metric.ball 0 s := by
        intro u hmem
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos,
          mem_sphere_zero_iff_norm.mp u.2, mul_one] at hmem
        exact hrs hmem
      have hzero : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s).indicator g
            (r • (u : EuclideanSpace ℝ (Fin n))) ∂(volume.toSphere) = 0 := by
        have : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
            (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s).indicator g
              (r • (u : EuclideanSpace ℝ (Fin n)))) = fun _ => 0 := by
          ext u; exact indicator_of_notMem (hnot u) g
        rw [this, integral_zero]
      rw [hzero, mul_zero, indicator_of_notMem (fun h : r ∈ Ioo (0 : ℝ) s => hrs h.2)]
  have hae := LocallyIntegrable.ae_hasDerivAt_integral hF_int.locallyIntegrable
  have hae_Ioi : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ c, HasDerivAt (fun s => ∫ t in c..s, F t) (F r) r :=
    ae_restrict_of_ae hae
  filter_upwards [hae_Ioi, ae_restrict_mem measurableSet_Ioi] with r hr_deriv hr_pos
  have hFr : F r = r ^ (n - 1) *
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g (r • (u : EuclideanSpace ℝ (Fin n))) ∂(volume.toSphere) := indicator_of_mem hr_pos _
  rw [← hFr]
  refine (hr_deriv 0).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hr_pos] with s hs
  exact hball_eq s hs

end AnalysisBase.Lp
