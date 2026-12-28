/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderTimeMarginal
import AnalysisBase.Domains.TorusMeasureDetermination

/-!
# Time sections of a function whose time derivative is a measure

Let `u ∈ L¹((0,T) × 𝕋ᵈ)` have weak time derivative a finite signed measure `τ` carried by the open
cylinder. We show that, outside one Lebesgue-null set `N` of times, the sections `u(t,·)` are
integrable on the torus and, for `s ≤ t` outside `N`,

`(u(t,·) - u(s,·)) dx = (τ restricted to (s,t] × 𝕋ᵈ)` pushed to the torus.

In particular `‖u(t,·) - u(s,·)‖_{L¹(𝕋ᵈ)} ≤ |τ|((s,t] × 𝕋ᵈ)`.

* `AnalysisBase.BoundedVariation.exists_countable_smooth_family`: a countable family of smooth
  periodic tests, uniformly dense in the smooth periodic tests.
* `AnalysisBase.BoundedVariation.section_measure_eq`: the identity of signed measures above.
* `AnalysisBase.BoundedVariation.section_l1_le`: the resulting `L¹` estimate.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

/-- A countable family of smooth periodic tests, uniformly dense among all of them. -/
theorem exists_countable_smooth_family (d : ℕ) :
    ∃ D : Set (SmoothPeriodic d), D.Countable ∧
      ∀ (θ : SmoothPeriodic d) (ε : ℝ), 0 < ε →
        ∃ θ' ∈ D, ∀ x, |θ.toTorus x - θ'.toTorus x| < ε := by
  let e : SmoothPeriodic d → C(UnitAddTorus (Fin d), ℝ) := fun θ =>
    ⟨θ.toTorus, AnalysisBase.Sobolev.TorusDensity.continuous_toTorus θ⟩
  let R : Set C(UnitAddTorus (Fin d), ℝ) := range e
  obtain ⟨t, htc, htd⟩ := TopologicalSpace.exists_countable_dense R
  choose g hg using fun p : R => p.2
  refine ⟨g '' t, htc.image g, fun θ ε hε => ?_⟩
  obtain ⟨r, hr, hdist⟩ := htd.exists_dist_lt (⟨e θ, ⟨θ, rfl⟩⟩ : R) hε
  refine ⟨g r, ⟨r, hr, rfl⟩, fun x => ?_⟩
  have h1 := ContinuousMap.dist_apply_le_dist (f := e θ) (g := r.1) x
  have h2 : (e (g r)) = r.1 := hg r
  have h3 : (g r).toTorus x = r.1 x := by rw [← h2]; rfl
  rw [h3]
  have h4 : dist (e θ) r.1 < ε := hdist
  have h5 : |θ.toTorus x - r.1 x| = dist ((e θ) x) (r.1 x) := by
    rw [Real.dist_eq]; rfl
  rw [h5]
  exact h1.trans_lt h4

/-- A functional on smooth periodic tests that is Lipschitz for the uniform distance and vanishes
on a uniformly dense family vanishes. -/
theorem eq_zero_of_countable_dense {d : ℕ} {D : Set (SmoothPeriodic d)}
    (hD : ∀ (θ : SmoothPeriodic d) (ε : ℝ), 0 < ε →
      ∃ θ' ∈ D, ∀ x, |θ.toTorus x - θ'.toTorus x| < ε)
    (E : SmoothPeriodic d → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hE : ∀ θ θ' : SmoothPeriodic d, ∀ ε : ℝ, (∀ x, |θ.toTorus x - θ'.toTorus x| ≤ ε) →
      |E θ - E θ'| ≤ K * ε)
    (h0 : ∀ θ ∈ D, E θ = 0) (θ : SmoothPeriodic d) : E θ = 0 := by
  by_contra hne
  have hpos : 0 < |E θ| := abs_pos.mpr hne
  set ε := |E θ| / (2 * (K + 1)) with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨θ', hθ', hx⟩ := hD θ ε hεpos
  have h1 := hE θ θ' ε (fun x => (hx x).le)
  rw [h0 θ' hθ', sub_zero] at h1
  have h2 : K * ε * (2 * (K + 1)) = K * |E θ| := by rw [hε]; field_simp
  nlinarith [h2, hpos, hK]

section Sections

variable {d : ℕ} {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}
  {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

/-- A bound on a spatial moment of a finite signed measure on a set of the cylinder. -/
theorem norm_setIntegral_snd_le (S : Set (ℝ × UnitAddTorus (Fin d))) {h : UnitAddTorus (Fin d) → ℝ}
    {ε : ℝ} (hε : ∀ x, |h x| ≤ ε) :
    ‖∫ᵛ z in S, h z.2 ∂•τ‖ ≤ ε * (τ.variation univ).toReal := by
  have hb : ∀ᵐ z ∂(τ.restrict S).variation, ‖h z.2‖ ≤ ε :=
    Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hε z.2
  have h1 : ‖∫ᵛ z, h z.2 ∂[ContinuousLinearMap.lsmul ℝ ℝ; τ.restrict S]‖ ≤
      ε * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
        (τ.restrict S).variation.real univ :=
    VectorMeasure.norm_integral_le_of_norm_le_const hb
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0)
  have h2 : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  have h3 : (τ.restrict S).variation.real univ ≤ (τ.variation univ).toReal := by
    by_cases hS : MeasurableSet S
    · rw [VectorMeasure.variation_restrict hS, measureReal_def]
      refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact measure_mono (subset_univ _)
    · rw [VectorMeasure.restrict_not_measurable _ hS]
      simp
  have h4 : ε * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ ε * 1 :=
    mul_le_mul_of_nonneg_left h2 hε0
  have h5 : 0 ≤ (τ.restrict S).variation.real univ := measureReal_nonneg
  have h6 : ε * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
      (τ.restrict S).variation.real univ ≤ ε * 1 * (τ.variation univ).toReal :=
    mul_le_mul h4 h3 h5 (by positivity)
  rw [mul_one] at h6
  exact h1.trans h6

/-- **Time sections differ by the spatial marginal of the time measure.** Outside a null set `N`
of times, the sections of `u` are integrable, and for `s ≤ t` outside `N`
`(u(t,·) - u(s,·)) dx` is the pushforward to the torus of `τ` restricted to `(s,t] × 𝕋ᵈ`. -/
theorem section_measure_eq (hT : 0 < T) (hu : Integrable u (cylinderMeasure d T))
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    (htime : TimeIdentity d T u τ) :
    ∃ N : Set ℝ, volume N = 0 ∧ ∀ t ∈ Ioo 0 T, t ∉ N →
      Integrable (fun x => u (t, x)) (torusMeasure d) ∧
      ∀ s ∈ Ioo 0 T, s ∉ N → s ≤ t →
        (torusMeasure d).withDensityᵥ (fun x => u (t, x) - u (s, x)) =
          (τ.restrict (Prod.fst ⁻¹' Ioc s t)).map Prod.snd := by
  obtain ⟨D, hDc, hDd⟩ := exists_countable_smooth_family d
  choose c hc using fun θ : SmoothPeriodic d => slice_primitive hT hu hτ htime θ
  have hu' : Integrable u ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := hu
  have hsec : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), Integrable (fun x => u (t, x)) (torusMeasure d) :=
    hu'.prod_right_ae
  have hD' : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ θ ∈ D,
      ∫ x, u (t, x) * θ.toTorus x ∂torusMeasure d =
        timeMarginal τ θ.toTorus (Iic t) + c θ :=
    (ae_ball_iff hDc).mpr fun θ _ => hc θ
  have hall := hsec.and hD'
  rw [ae_restrict_iff' measurableSet_Ioo] at hall
  refine ⟨_, ae_iff.mp hall, fun t htm ht => ?_⟩
  simp only [mem_ofPred_eq, not_not] at ht
  obtain ⟨hts, htD⟩ := ht htm
  refine ⟨hts, fun s hsm hs hst => ?_⟩
  simp only [mem_ofPred_eq, not_not] at hs
  obtain ⟨hss, hsD⟩ := hs hsm
  set S : Set (ℝ × UnitAddTorus (Fin d)) := Prod.fst ⁻¹' Ioc s t with hSdef
  have hS : MeasurableSet S := measurable_fst measurableSet_Ioc
  set f : UnitAddTorus (Fin d) → ℝ := fun x => u (t, x) - u (s, x) with hfdef
  have hfi : Integrable f (torusMeasure d) := hts.sub hss
  -- the two functionals on smooth tests
  let A : SmoothPeriodic d → ℝ := fun θ => ∫ x, f x * θ.toTorus x ∂torusMeasure d
  let B : SmoothPeriodic d → ℝ := fun θ => ∫ᵛ z in S, θ.toTorus z.2 ∂•τ
  have hAθ (θ : SmoothPeriodic d) : Integrable (fun x => f x * θ.toTorus x) (torusMeasure d) := by
    obtain ⟨C, hC⟩ := exists_bound_toTorus θ
    exact hfi.mul_bdd (measurable_toTorus θ).aestronglyMeasurable
      (Eventually.of_forall hC)
  have hBθ (θ : SmoothPeriodic d) :
      (τ.restrict S).Integrable (fun z : ℝ × UnitAddTorus (Fin d) => θ.toTorus z.2) := by
    obtain ⟨C, hC⟩ := exists_bound_toTorus θ
    exact integrable_comp_snd (measurable_toTorus θ) hC
  have hdense : ∀ θ ∈ D, A θ - B θ = 0 := by
    intro θ hθ
    obtain ⟨C, hC⟩ := exists_bound_toTorus θ
    have e1 := htD θ hθ
    have e2 := hsD θ hθ
    have hit : Integrable (fun x => u (t, x) * θ.toTorus x) (torusMeasure d) :=
      hts.mul_bdd (measurable_toTorus θ).aestronglyMeasurable (Eventually.of_forall hC)
    have his : Integrable (fun x => u (s, x) * θ.toTorus x) (torusMeasure d) :=
      hss.mul_bdd (measurable_toTorus θ).aestronglyMeasurable (Eventually.of_forall hC)
    have hA : A θ = (∫ x, u (t, x) * θ.toTorus x ∂torusMeasure d) -
        ∫ x, u (s, x) * θ.toTorus x ∂torusMeasure d := by
      rw [← integral_sub hit his]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hfdef]; ring
    have hB : B θ = timeMarginal τ θ.toTorus (Iic t) - timeMarginal τ θ.toTorus (Iic s) := by
      have h1 : timeMarginal τ θ.toTorus (Iic t) =
          timeMarginal τ θ.toTorus (Iic s) + timeMarginal τ θ.toTorus (Ioc s t) := by
        have hdisj : Disjoint (Iic s) (Ioc s t) :=
          Set.disjoint_left.mpr fun x hx hx' => absurd hx'.1 (not_lt.mpr hx)
        rw [← VectorMeasure.of_union hdisj measurableSet_Iic measurableSet_Ioc,
          Set.Iic_union_Ioc_eq_Iic hst]
      rw [h1, add_sub_cancel_left, timeMarginal_apply (measurable_toTorus θ) hC measurableSet_Ioc]
    rw [hA, hB, e1, e2]; ring
  -- Lipschitz estimate
  have hlip : ∀ θ θ' : SmoothPeriodic d, ∀ ε : ℝ,
      (∀ x, |θ.toTorus x - θ'.toTorus x| ≤ ε) →
      |(A θ - B θ) - (A θ' - B θ')| ≤
        ((∫ x, |f x| ∂torusMeasure d) + (τ.variation univ).toReal) * ε := by
    intro θ θ' ε hx
    have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hx (Classical.arbitrary _))
    have h1 : |A θ - A θ'| ≤ (∫ x, |f x| ∂torusMeasure d) * ε := by
      rw [← integral_sub (hAθ θ) (hAθ θ'), ← Real.norm_eq_abs]
      calc ‖∫ x, (f x * θ.toTorus x - f x * θ'.toTorus x) ∂torusMeasure d‖
          ≤ ∫ x, |f x| * ε ∂torusMeasure d := by
            refine norm_integral_le_of_norm_le (hfi.norm.mul_const ε) (Eventually.of_forall ?_)
            intro x
            rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hx x) (abs_nonneg _)
        _ = (∫ x, |f x| ∂torusMeasure d) * ε := by rw [integral_mul_const]
    have h2 : |B θ - B θ'| ≤ ε * (τ.variation univ).toReal := by
      have hsub : B θ - B θ' = ∫ᵛ z in S, (θ.toTorus z.2 - θ'.toTorus z.2) ∂•τ := by
        exact (VectorMeasure.integral_fun_sub (hBθ θ) (hBθ θ')).symm
      rw [hsub, ← Real.norm_eq_abs]
      exact norm_setIntegral_snd_le S (h := fun x => θ.toTorus x - θ'.toTorus x) hx
    calc |(A θ - B θ) - (A θ' - B θ')| = |(A θ - A θ') - (B θ - B θ')| := by ring_nf
      _ ≤ |A θ - A θ'| + |B θ - B θ'| := abs_sub _ _
      _ ≤ _ := by nlinarith [h1, h2]
  have hzero : ∀ θ : SmoothPeriodic d, A θ - B θ = 0 :=
    eq_zero_of_countable_dense hDd (fun θ => A θ - B θ)
      (add_nonneg (integral_nonneg fun x => abs_nonneg _) ENNReal.toReal_nonneg) hlip hdense
  -- identify the two signed measures
  have hsub0 : (torusMeasure d).withDensityᵥ f -
      (τ.restrict S).map Prod.snd = 0 := by
    apply signedMeasure_eq_zero_of_smoothPeriodic
    intro θ
    obtain ⟨C, hC⟩ := exists_bound_toTorus θ
    have hg := measurable_toTorus θ
    have hi1 : ((torusMeasure d).withDensityᵥ f).Integrable θ.toTorus :=
      integrable_withDensityᵥ_bounded hfi hg.aestronglyMeasurable (Eventually.of_forall hC)
    have hi2 : ((τ.restrict S).map Prod.snd).Integrable θ.toTorus :=
      integrable_of_bounded_signed _ hg.aestronglyMeasurable (Eventually.of_forall hC)
    rw [VectorMeasure.integral_sub_vectorMeasure hi1 hi2]
    have hm := hg.aestronglyMeasurable
      (μ := (τ.restrict S).variation.map Prod.snd)
    rw [VectorMeasure.integral_map measurable_snd hm (hBθ θ),
      integral_withDensityᵥ_bounded hfi hg.aestronglyMeasurable (Eventually.of_forall hC)]
    have := hzero θ
    simp only [A, B] at this
    rw [show (∫ x, θ.toTorus x * f x ∂torusMeasure d) =
      ∫ x, f x * θ.toTorus x ∂torusMeasure d from integral_congr_ae
        (Eventually.of_forall fun x => mul_comm _ _)]
    exact this
  exact sub_eq_zero.mp hsub0

/-- **`L¹` estimate for time differences.** -/
theorem section_l1_le (hT : 0 < T) (hu : Integrable u (cylinderMeasure d T))
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    (htime : TimeIdentity d T u τ) :
    ∃ N : Set ℝ, volume N = 0 ∧ ∀ t ∈ Ioo 0 T, t ∉ N →
      Integrable (fun x => u (t, x)) (torusMeasure d) ∧
      ∀ s ∈ Ioo 0 T, s ∉ N → s ≤ t →
        ∫ x, |u (t, x) - u (s, x)| ∂torusMeasure d ≤
          (τ.variation (Prod.fst ⁻¹' Ioc s t)).toReal := by
  obtain ⟨N, hN, hsec⟩ := section_measure_eq hT hu hτ htime
  refine ⟨N, hN, fun t htm ht => ?_⟩
  obtain ⟨hts, hrest⟩ := hsec t htm ht
  refine ⟨hts, fun s hsm hs hst => ?_⟩
  have heq := hrest s hsm hs hst
  have hss := (hsec s hsm hs).1
  have hfi : Integrable (fun x => u (t, x) - u (s, x)) (torusMeasure d) := hts.sub hss
  have hS : MeasurableSet (Prod.fst ⁻¹' Ioc s t : Set (ℝ × UnitAddTorus (Fin d))) :=
    measurable_fst measurableSet_Ioc
  have h1 : (((torusMeasure d).withDensityᵥ fun x => u (t, x) - u (s, x)).variation) univ =
      ENNReal.ofReal (∫ x, |u (t, x) - u (s, x)| ∂torusMeasure d) := by
    rw [Measure.variation_withDensityᵥ hfi, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_norm_eq_lintegral_enorm hfi]
    simp only [Real.norm_eq_abs]
  have h2 : ((τ.restrict (Prod.fst ⁻¹' Ioc s t)).map Prod.snd).variation univ ≤
      τ.variation (Prod.fst ⁻¹' Ioc s t) := by
    refine (Measure.le_iff'.mp VectorMeasure.variation_map_le univ).trans ?_
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
      VectorMeasure.variation_restrict hS, Measure.restrict_apply MeasurableSet.univ,
      univ_inter]
  rw [heq] at h1
  have h3 : ENNReal.ofReal (∫ x, |u (t, x) - u (s, x)| ∂torusMeasure d) ≤
      τ.variation (Prod.fst ⁻¹' Ioc s t) := h1 ▸ h2
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp h3

end Sections

end

end AnalysisBase.BoundedVariation
