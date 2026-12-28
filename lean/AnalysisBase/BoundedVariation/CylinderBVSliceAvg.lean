/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderBVSliceBound

/-!
# Forward time averages and continuity of the time translation in `L¹`

* `AnalysisBase.BoundedVariation.tendsto_timeTranslate_L1`: `‖F(· + r e_t) - F‖_{L¹} → 0` as
  `r → 0`, for `F ∈ L¹(ℝ × 𝕋ᵈ)`.
* `AnalysisBase.BoundedVariation.timeAvg`: the forward time average
  `A_h f (t,x) = h⁻¹ ∫₀ʰ f (t + r, x) dr`, cut to `t ∈ (0, T - h)`.
* `AnalysisBase.BoundedVariation.tendsto_timeAvg_L1`: `A_h f → f` in `L¹` of the cylinder.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Translate

variable {d : ℕ}

instance bulkMeasure_regular (d : ℕ) : (bulkMeasure d).Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

/-- The `L¹` modulus of continuity of a compactly supported continuous function. -/
theorem tendsto_translate_L1_of_continuous {g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun r : ℝ => ∫ z, ‖g (z.1 + r, z.2) - g z‖ ∂bulkMeasure d) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hK : IsCompact (Metric.cthickening 1 (tsupport g)) := IsCompact.cthickening hc
  have hKfin : (bulkMeasure d) (Metric.cthickening 1 (tsupport g)) < ∞ := hK.measure_lt_top
  set V := ((bulkMeasure d) (Metric.cthickening 1 (tsupport g))).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hu := hg.uniformContinuous_of_tendsto_cocompact hc.is_zero_at_infty
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.mp hu (ε / (2 * (V + 1)))
    (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ one_pos)] with r hr
  have hr' : |r| < min δ 1 := by simpa [Real.dist_eq] using hr
  have hrδ : |r| < δ := lt_of_lt_of_le hr' (min_le_left _ _)
  have hr1 : |r| < 1 := lt_of_lt_of_le hr' (min_le_right _ _)
  have hpt : ∀ z : ℝ × UnitAddTorus (Fin d),
      ‖g (z.1 + r, z.2) - g z‖ ≤
        (Metric.cthickening 1 (tsupport g)).indicator
          (fun _ => ε / (2 * (V + 1))) z := by
    intro z
    by_cases hz : z ∈ Metric.cthickening 1 (tsupport g)
    · rw [indicator_of_mem hz, Real.norm_eq_abs]
      have : dist (z.1 + r, z.2) z < δ := by
        rw [Prod.dist_eq]
        simp [Real.dist_eq, hrδ, hδ]
      exact (hδg this).le
    · rw [indicator_of_notMem hz]
      have h1 : g z = 0 := by
        by_contra hne
        exact hz (Metric.self_subset_cthickening _ (subset_tsupport g hne))
      have h2 : g (z.1 + r, z.2) = 0 := by
        by_contra hne
        apply hz
        refine Metric.mem_cthickening_of_dist_le z (z.1 + r, z.2) 1 (tsupport g)
          (subset_tsupport g hne) ?_
        rw [Prod.dist_eq]
        simp only [Real.dist_eq, dist_self]
        rw [max_eq_left (abs_nonneg _)]
        have : |z.1 - (z.1 + r)| = |r| := by rw [sub_add_cancel_left, abs_neg]
        rw [this]; exact hr1.le
      rw [h1, h2]; simp
  have hgi : Integrable g (bulkMeasure d) := hg.integrable_of_hasCompactSupport hc
  have hgs : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => g (z.1 + r, z.2)) (bulkMeasure d) :=
    (timeShift_measurePreserving d r).integrable_comp_of_integrable hgi
  have hint : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => ‖g (z.1 + r, z.2) - g z‖)
      (bulkMeasure d) := (hgs.sub hgi).norm
  have hind : Integrable ((Metric.cthickening 1 (tsupport g)).indicator
      (fun _ => ε / (2 * (V + 1)))) (bulkMeasure d) :=
    (integrable_indicator_iff hK.isClosed.measurableSet).mpr
      (integrableOn_const hKfin.ne)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
  calc ∫ z, ‖g (z.1 + r, z.2) - g z‖ ∂bulkMeasure d
      ≤ ∫ z, (Metric.cthickening 1 (tsupport g)).indicator
          (fun _ => ε / (2 * (V + 1))) z ∂bulkMeasure d := integral_mono hint hind hpt
    _ = V * (ε / (2 * (V + 1))) := by
        rw [integral_indicator_const _ hK.isClosed.measurableSet, smul_eq_mul, measureReal_def]
    _ < ε := by
        have : V * (ε / (2 * (V + 1))) = ε * (V / (2 * (V + 1))) := by ring
        rw [this]
        have : V / (2 * (V + 1)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        nlinarith

/-- **Continuity of the time translation in `L¹`.** -/
theorem tendsto_timeTranslate_L1 {F : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hF : Integrable F (bulkMeasure d)) :
    Tendsto (fun r : ℝ => ∫ z, ‖F (z.1 + r, z.2) - F z‖ ∂bulkMeasure d) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hgc, hgF, hgcont, hgint⟩ := hF.exists_hasCompactSupport_integral_sub_le
    (ε := ε / 4) (by positivity)
  have hg := tendsto_translate_L1_of_continuous hgcont hgc
  rw [Metric.tendsto_nhds] at hg
  filter_upwards [hg (ε / 2) (by positivity)] with r hr
  rw [Real.dist_eq, sub_zero] at hr ⊢
  have hn : ∀ z : ℝ × UnitAddTorus (Fin d), 0 ≤ ‖F (z.1 + r, z.2) - F z‖ := fun z => norm_nonneg _
  rw [abs_of_nonneg (integral_nonneg hn)]
  have hgr : 0 ≤ ∫ z, ‖g (z.1 + r, z.2) - g z‖ ∂bulkMeasure d :=
    integral_nonneg fun z => norm_nonneg _
  rw [abs_of_nonneg hgr] at hr
  have hFs : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => F (z.1 + r, z.2)) (bulkMeasure d) :=
    (timeShift_measurePreserving d r).integrable_comp_of_integrable hF
  have hgi : Integrable g (bulkMeasure d) := hgint
  have hgs : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => g (z.1 + r, z.2)) (bulkMeasure d) :=
    (timeShift_measurePreserving d r).integrable_comp_of_integrable hgi
  have hshift : ∫ z, ‖F (z.1 + r, z.2) - g (z.1 + r, z.2)‖ ∂bulkMeasure d =
      ∫ z, ‖F z - g z‖ ∂bulkMeasure d :=
    (timeShift_measurePreserving d r).integral_comp' (fun z => ‖F z - g z‖)
  have hpt : ∀ z : ℝ × UnitAddTorus (Fin d), ‖F (z.1 + r, z.2) - F z‖ ≤
      ‖F (z.1 + r, z.2) - g (z.1 + r, z.2)‖ + ‖g (z.1 + r, z.2) - g z‖ + ‖F z - g z‖ := by
    intro z
    calc ‖F (z.1 + r, z.2) - F z‖
        = ‖(F (z.1 + r, z.2) - g (z.1 + r, z.2)) + (g (z.1 + r, z.2) - g z) -
            (F z - g z)‖ := by congr 1; ring
      _ ≤ ‖(F (z.1 + r, z.2) - g (z.1 + r, z.2)) + (g (z.1 + r, z.2) - g z)‖ + ‖F z - g z‖ :=
          norm_sub_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  have hi1 : Integrable (fun z : ℝ × UnitAddTorus (Fin d) =>
      ‖F (z.1 + r, z.2) - g (z.1 + r, z.2)‖) (bulkMeasure d) := (hFs.sub hgs).norm
  have hi2 : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => ‖g (z.1 + r, z.2) - g z‖)
      (bulkMeasure d) := (hgs.sub hgi).norm
  have hi3 : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => ‖F z - g z‖) (bulkMeasure d) :=
    (hF.sub hgi).norm
  have hi12 : Integrable (fun z : ℝ × UnitAddTorus (Fin d) =>
      ‖F (z.1 + r, z.2) - g (z.1 + r, z.2)‖ + ‖g (z.1 + r, z.2) - g z‖) (bulkMeasure d) :=
    hi1.add hi2
  have hi123 : Integrable (fun z : ℝ × UnitAddTorus (Fin d) =>
      ‖F (z.1 + r, z.2) - g (z.1 + r, z.2)‖ + ‖g (z.1 + r, z.2) - g z‖ + ‖F z - g z‖)
      (bulkMeasure d) := hi12.add hi3
  have hsum : ∫ z, (‖F (z.1 + r, z.2) - g (z.1 + r, z.2)‖ + ‖g (z.1 + r, z.2) - g z‖ +
      ‖F z - g z‖) ∂bulkMeasure d =
      (∫ z, ‖F (z.1 + r, z.2) - g (z.1 + r, z.2)‖ ∂bulkMeasure d) +
        (∫ z, ‖g (z.1 + r, z.2) - g z‖ ∂bulkMeasure d) + ∫ z, ‖F z - g z‖ ∂bulkMeasure d := by
    rw [integral_add hi12 hi3, integral_add hi1 hi2]
  calc ∫ z, ‖F (z.1 + r, z.2) - F z‖ ∂bulkMeasure d
      ≤ ∫ z, (‖F (z.1 + r, z.2) - g (z.1 + r, z.2)‖ + ‖g (z.1 + r, z.2) - g z‖ +
          ‖F z - g z‖) ∂bulkMeasure d := integral_mono ((hFs.sub hF).norm) hi123 hpt
    _ < ε := by rw [hsum, hshift]; linarith

end Translate

section Avg

variable {d : ℕ} {T : ℝ}

/-- The forward time average `h⁻¹ ∫₀ʰ f (t + r, x) dr` on `t ∈ (0, T - h)`, zero elsewhere. -/
def timeAvg (T h : ℝ) (f : ℝ × UnitAddTorus (Fin d) → ℝ) : ℝ × UnitAddTorus (Fin d) → ℝ :=
  (Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d)))).indicator
    (fun z => h⁻¹ * ∫ r in Ioc 0 h, f (z.1 + r, z.2))

/-- The map `(z, r) ↦ F (z + r e_t)` is integrable for the product of the bulk measure with
Lebesgue measure on `(0,h]`. -/
theorem integrable_translate_prod {F : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hF : Integrable F (bulkMeasure d)) (hFm : Measurable F) (h : ℝ) :
    Integrable (fun p : (ℝ × UnitAddTorus (Fin d)) × ℝ => F (p.1.1 + p.2, p.1.2))
      ((bulkMeasure d).prod (volume.restrict (Ioc 0 h))) := by
  have hm : Measurable (fun p : (ℝ × UnitAddTorus (Fin d)) × ℝ => F (p.1.1 + p.2, p.1.2)) :=
    hFm.comp (((measurable_fst.comp measurable_fst).add measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact Eventually.of_forall fun r =>
      (timeShift_measurePreserving d r).integrable_comp_of_integrable hF
  · have : (fun r : ℝ => ∫ z, ‖F (z.1 + r, z.2)‖ ∂bulkMeasure d) =
        fun _ => ∫ z, ‖F z‖ ∂bulkMeasure d := by
      funext r
      exact (timeShift_measurePreserving d r).integral_comp' (fun z => ‖F z‖)
    rw [this]
    exact integrable_const _

/-- The tail of the cylinder near the final time carries little mass of an integrable function. -/
theorem tendsto_tail_integral {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) :
    Tendsto (fun h : ℝ => ∫ z, {z : ℝ × UnitAddTorus (Fin d) | T - h ≤ z.1}.indicator
      (fun z => ‖f z‖) z ∂cylinderMeasure d T) (𝓝[>] 0) (𝓝 0) := by
  have hae : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have key : Tendsto (fun h : ℝ => ∫ z, {z : ℝ × UnitAddTorus (Fin d) | T - h ≤ z.1}.indicator
      (fun z => ‖f z‖) z ∂cylinderMeasure d T) (𝓝[>] 0)
      (𝓝 (∫ z, (0 : ℝ) ∂cylinderMeasure d T)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖) ?_ ?_ hf.norm ?_
    · exact Eventually.of_forall fun h => (hf.norm.aestronglyMeasurable).indicator
        (measurableSet_le measurable_const measurable_fst)
    · exact Eventually.of_forall fun h => Eventually.of_forall fun z => by
        by_cases hz : z ∈ {z : ℝ × UnitAddTorus (Fin d) | T - h ≤ z.1}
        · rw [indicator_of_mem hz]; simp
        · rw [indicator_of_notMem hz]; simp
    · filter_upwards [hae] with z hz
      refine tendsto_const_nhds.congr' ?_
      have : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < T - z.1 := by
        have hp : (0 : ℝ) < T - z.1 := by linarith [hz.2]
        filter_upwards [Ioo_mem_nhdsGT hp] with h hh using hh.2
      filter_upwards [this] with h hh
      have : z ∉ {z : ℝ × UnitAddTorus (Fin d) | T - h ≤ z.1} := by
        simp only [mem_setOf_eq, not_le]; linarith
      rw [indicator_of_notMem this]

  simpa using key

/-- The oscillation of `f` over a forward time window, `f` extended by zero off the cylinder. -/
def timeOsc (T h : ℝ) (f : ℝ × UnitAddTorus (Fin d) → ℝ) (z : ℝ × UnitAddTorus (Fin d)) : ℝ :=
  h⁻¹ * ∫ r in Ioc 0 h, ‖(Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))).indicator f
    (z.1 + r, z.2) - (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))).indicator f z‖

/-- The part of `f` near the final time. -/
def timeTail (T h : ℝ) (f : ℝ × UnitAddTorus (Fin d) → ℝ) : ℝ × UnitAddTorus (Fin d) → ℝ :=
  {z : ℝ × UnitAddTorus (Fin d) | T - h ≤ z.1}.indicator (fun z => ‖f z‖)

theorem timeOsc_nonneg (T h : ℝ) (hh : 0 < h) (f : ℝ × UnitAddTorus (Fin d) → ℝ)
    (z : ℝ × UnitAddTorus (Fin d)) : 0 ≤ timeOsc T h f z :=
  mul_nonneg (inv_nonneg.mpr hh.le) (integral_nonneg fun r => norm_nonneg _)

theorem timeTail_nonneg (T h : ℝ) (f : ℝ × UnitAddTorus (Fin d) → ℝ)
    (z : ℝ × UnitAddTorus (Fin d)) : 0 ≤ timeTail T h f z := by
  unfold timeTail
  by_cases hz : z ∈ {z : ℝ × UnitAddTorus (Fin d) | T - h ≤ z.1}
  · simp only [indicator_of_mem hz]; exact norm_nonneg _
  · simp only [indicator_of_notMem hz]; exact le_rfl

theorem integrable_timeTail (T h : ℝ) {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) : Integrable (timeTail T h f) (cylinderMeasure d T) :=
  hf.norm.indicator (measurableSet_le measurable_const measurable_fst)

theorem integrable_timeOsc {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) (hfm : Measurable f) {h : ℝ} (hh : 0 < h) :
    Integrable (timeOsc T h f) (cylinderMeasure d T) := by
  have hSm : MeasurableSet (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have hFm : Measurable ((Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))).indicator f) :=
    hfm.indicator hSm
  have hFi : Integrable ((Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))).indicator f)
      (bulkMeasure d) :=
    (integrable_indicator_iff hSm).mpr (by rwa [IntegrableOn, ← cylinderMeasure_eq_restrict])
  have hGi := integrable_translate_prod hFi hFm h
  have hFst := hFi.comp_fst (volume.restrict (Ioc 0 h))
  have hDi := (hGi.sub hFst).norm
  have : Integrable (timeOsc T h f) (bulkMeasure d) := (hDi.integral_prod_left).const_mul h⁻¹
  rw [cylinderMeasure_eq_restrict]; exact this.integrableOn

/-- The key pointwise estimate for the forward average. -/
theorem timeAvg_sub_le (hT : 0 < T) {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) (hfm : Measurable f) {h : ℝ} (hh0 : 0 < h) :
    ∀ᵐ z ∂cylinderMeasure d T,
      ‖timeAvg T h f z - f z‖ ≤ timeOsc T h f z + timeTail T h f z := by
  have hSm : MeasurableSet (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  set F : ℝ × UnitAddTorus (Fin d) → ℝ :=
    (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))).indicator f with hF
  have hFm : Measurable F := hfm.indicator hSm
  have hFi : Integrable F (bulkMeasure d) :=
    (integrable_indicator_iff hSm).mpr (by rwa [IntegrableOn, ← cylinderMeasure_eq_restrict])
  have hGi := integrable_translate_prod hFi hFm h
  have hGae : ∀ᵐ z ∂bulkMeasure d,
      Integrable (fun r => F (z.1 + r, z.2)) (volume.restrict (Ioc 0 h)) := hGi.prod_right_ae
  rw [cylinderMeasure_eq_restrict]
  filter_upwards [ae_restrict_of_ae hGae, ae_restrict_mem hSm] with z hz hzS
  by_cases hz2 : z.1 < T - h
  · have hzB : z ∈ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
      ⟨⟨hzS.1.1, hz2⟩, trivial⟩
    have hFz : F z = f z := by rw [hF]; exact indicator_of_mem hzS _
    have hFr : ∀ r ∈ Ioc 0 h, F (z.1 + r, z.2) = f (z.1 + r, z.2) := fun r hr => by
      rw [hF]
      exact indicator_of_mem (show (z.1 + r, z.2) ∈ Ioo 0 T ×ˢ (univ : Set _) from
        ⟨⟨by linarith [hzS.1.1, hr.1], by linarith [hr.2]⟩, trivial⟩) _
    have havg : timeAvg T h f z = h⁻¹ * ∫ r in Ioc 0 h, F (z.1 + r, z.2) := by
      unfold timeAvg
      rw [indicator_of_mem hzB]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioc (fun r hr => (hFr r hr).symm)
    have hconst : ∫ r in Ioc 0 h, F z ∂volume = h * F z := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hh0.le]; simp
    have hdiff : timeAvg T h f z - f z =
        h⁻¹ * ∫ r in Ioc 0 h, (F (z.1 + r, z.2) - F z) := by
      rw [havg, integral_sub hz (integrable_const _), hconst, hFz]
      field_simp
    calc ‖timeAvg T h f z - f z‖ = h⁻¹ * ‖∫ r in Ioc 0 h, (F (z.1 + r, z.2) - F z)‖ := by
          rw [hdiff, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hh0.le)]
      _ ≤ h⁻¹ * ∫ r in Ioc 0 h, ‖F (z.1 + r, z.2) - F z‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hh0.le)
      _ = timeOsc T h f z := rfl
      _ ≤ timeOsc T h f z + timeTail T h f z := le_add_of_nonneg_right (timeTail_nonneg T h f z)
  · have hzn : z ∉ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
      fun hh' => hz2 hh'.1.2
    have hzt : z ∈ {z : ℝ × UnitAddTorus (Fin d) | T - h ≤ z.1} := by
      simp only [mem_ofPred_eq]; linarith [not_lt.mp hz2]
    have : timeAvg T h f z = 0 := by unfold timeAvg; rw [indicator_of_notMem hzn]
    rw [this, zero_sub, norm_neg]
    have : timeTail T h f z = ‖f z‖ := by unfold timeTail; simp only [indicator_of_mem hzt]
    rw [this]
    exact le_add_of_nonneg_left (timeOsc_nonneg T h hh0 f z)

theorem measurable_timeAvg {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hfm : Measurable f) (T h : ℝ) :
    Measurable (timeAvg T h f) := by
  unfold timeAvg
  refine Measurable.indicator ?_ (measurableSet_Ioo.prod MeasurableSet.univ)
  have hm : Measurable (fun p : (ℝ × UnitAddTorus (Fin d)) × ℝ => f (p.1.1 + p.2, p.1.2)) :=
    hfm.comp (((measurable_fst.comp measurable_fst).add measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))
  exact (hm.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Ioc 0 h))).measurable.const_mul _

/-- The forward average of an integrable function is integrable. -/
theorem integrable_timeAvg (hT : 0 < T) {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) (hfm : Measurable f) {h : ℝ} (hh0 : 0 < h) :
    Integrable (timeAvg T h f) (cylinderMeasure d T) := by
  have hdom : Integrable (fun z => timeOsc T h f z + timeTail T h f z + ‖f z‖)
      (cylinderMeasure d T) :=
    ((integrable_timeOsc hf hfm hh0).add (integrable_timeTail T h hf)).add hf.norm
  refine hdom.mono' (measurable_timeAvg hfm T h).aestronglyMeasurable ?_
  filter_upwards [timeAvg_sub_le hT hf hfm hh0] with z hz
  calc ‖timeAvg T h f z‖ = ‖(timeAvg T h f z - f z) + f z‖ := by rw [sub_add_cancel]
    _ ≤ ‖timeAvg T h f z - f z‖ + ‖f z‖ := norm_add_le _ _
    _ ≤ timeOsc T h f z + timeTail T h f z + ‖f z‖ := by linarith

/-- **Forward time averages converge in `L¹`.** -/
theorem tendsto_timeAvg_L1 (hT : 0 < T) {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) (hfm : Measurable f) :
    Tendsto (fun h : ℝ => ∫ z, ‖timeAvg T h f z - f z‖ ∂cylinderMeasure d T)
      (𝓝[>] 0) (𝓝 0) := by
  have hSm : MeasurableSet (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  set F : ℝ × UnitAddTorus (Fin d) → ℝ :=
    (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))).indicator f with hF
  have hFm : Measurable F := hfm.indicator hSm
  have hFi : Integrable F (bulkMeasure d) :=
    (integrable_indicator_iff hSm).mpr (by rwa [IntegrableOn, ← cylinderMeasure_eq_restrict])
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hosc := tendsto_timeTranslate_L1 hFi
  rw [Metric.tendsto_nhds] at hosc
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp (hosc (ε / 2) (by positivity))
  have htail : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∫ z, timeTail T h f z ∂cylinderMeasure d T < ε / 2 :=
    (tendsto_tail_integral hf).eventually (gt_mem_nhds (by positivity))
  filter_upwards [htail, Ioo_mem_nhdsGT (lt_min hδ hT)] with h htl hh
  have hh0 : 0 < h := hh.1
  have hhδ : h < δ := lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hGi := integrable_translate_prod hFi hFm h
  have hFst := hFi.comp_fst (volume.restrict (Ioc 0 h))
  have hDi : Integrable (fun p : (ℝ × UnitAddTorus (Fin d)) × ℝ =>
      ‖F (p.1.1 + p.2, p.1.2) - F p.1‖) ((bulkMeasure d).prod (volume.restrict (Ioc 0 h))) :=
    (hGi.sub hFst).norm
  have hoscInt : Integrable (timeOsc T h f) (bulkMeasure d) :=
    (hDi.integral_prod_left).const_mul h⁻¹
  have hoscInt' := integrable_timeOsc hf hfm hh0
  have htlInt := integrable_timeTail T h hf
  have hoscle : ∫ z, timeOsc T h f z ∂cylinderMeasure d T ≤ ε / 2 := by
    have h1 : ∫ z, timeOsc T h f z ∂cylinderMeasure d T ≤ ∫ z, timeOsc T h f z ∂bulkMeasure d := by
      rw [cylinderMeasure_eq_restrict]
      exact setIntegral_le_integral hoscInt (Eventually.of_forall (timeOsc_nonneg T h hh0 f))
    refine h1.trans ?_
    have h2 : ∫ z, timeOsc T h f z ∂bulkMeasure d =
        h⁻¹ * ∫ z, (∫ r in Ioc 0 h, ‖F (z.1 + r, z.2) - F z‖) ∂bulkMeasure d := by
      exact integral_const_mul _ _
    have h3 : ∫ z, (∫ r in Ioc 0 h, ‖F (z.1 + r, z.2) - F z‖) ∂bulkMeasure d =
        ∫ r in Ioc 0 h, (∫ z, ‖F (z.1 + r, z.2) - F z‖ ∂bulkMeasure d) :=
      integral_integral_swap hDi
    have h4 : ∫ r in Ioc 0 h, (∫ z, ‖F (z.1 + r, z.2) - F z‖ ∂bulkMeasure d) ≤
        ∫ r in Ioc 0 h, ε / 2 := by
      refine setIntegral_mono_on hDi.integral_prod_right (integrable_const _) measurableSet_Ioc
        fun r hr => ?_
      have := hδ' (y := r) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; linarith [hr.2])
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun z => norm_nonneg _)] at this
      exact this.le
    rw [h2, h3]
    calc h⁻¹ * ∫ r in Ioc 0 h, (∫ z, ‖F (z.1 + r, z.2) - F z‖ ∂bulkMeasure d)
        ≤ h⁻¹ * ∫ r in Ioc 0 h, ε / 2 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hh0.le)
      _ = ε / 2 := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hh0.le]
          simp only [smul_eq_mul, sub_zero]
          field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
  calc ∫ z, ‖timeAvg T h f z - f z‖ ∂cylinderMeasure d T
      ≤ ∫ z, (timeOsc T h f z + timeTail T h f z) ∂cylinderMeasure d T :=
        integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _)
          (hoscInt'.add htlInt) (timeAvg_sub_le hT hf hfm hh0)
    _ = ∫ z, timeOsc T h f z ∂cylinderMeasure d T + ∫ z, timeTail T h f z ∂cylinderMeasure d T :=
        integral_add hoscInt' htlInt
    _ < ε := by linarith

end Avg

end

end AnalysisBase.BoundedVariation
