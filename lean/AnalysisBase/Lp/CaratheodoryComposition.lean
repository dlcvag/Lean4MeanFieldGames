/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Nemytskii

/-!
# Caratheodory sections and Euclidean composition

These results implement M1–M3 of `GU_EARLY_PLAN.md`, section 5 (3 November 2026).
Source: Gomes–Üçer, `gomesExistenceStructureFirstOrder2026`, `main.tex` line 206 and
lines 1477–1497. Relative Lebesgue measure recovers every nonnegative-density section,
including density zero; genuine derivative evidence supplies measurable gradient sections.
Euclidean composition reuses the scalar Caratheodory theorem coordinatewise.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace AnalysisBase.Lp

private theorem nnreal_comap_isOpenPosMeasure :
    (Measure.comap (fun m : ℝ≥0 => (m : ℝ)) volume).IsOpenPosMeasure := by
  refine ⟨fun U hU hUn => ?_⟩
  obtain ⟨x, hx⟩ := hUn
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hsub : Ioo (x : ℝ) ((x : ℝ) + ε) ⊆ ((↑) : ℝ≥0 → ℝ) '' U := by
    intro y hy
    refine ⟨⟨y, le_trans x.coe_nonneg hy.1.le⟩, hball ?_, rfl⟩
    change dist y (x : ℝ) < ε
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
    linarith [hy.2]
  rw [NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  have hpos : 0 < volume (Ioo (x : ℝ) ((x : ℝ) + ε)) :=
    (Measure.measure_Ioo_pos volume).mpr (lt_add_of_pos_right _ hε)
  exact (hpos.trans_le (measure_mono hsub)).ne'

/-- Every parameter section for relative Lebesgue measure on momentum/nonnegative density. -/
theorem aestronglyMeasurable_sections_nonnegative_density
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {d : ℕ}
    {H : Ω → (EuclideanSpace ℝ (Fin d) × ℝ≥0) → ℝ}
    (hmeas : AEStronglyMeasurable
      (fun z : Ω × (EuclideanSpace ℝ (Fin d) × ℝ≥0) => H z.1 z.2)
      (μ.prod ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        (Measure.comap (fun m : ℝ≥0 => (m : ℝ)) volume))))
    (hcont : ∀ᵐ z ∂μ, Continuous (H z)) :
    ∀ v, AEStronglyMeasurable (fun z => H z v) μ := by
  let ν : Measure ℝ≥0 := Measure.comap (fun m : ℝ≥0 => (m : ℝ)) volume
  let : IsFiniteMeasureOnCompacts ν :=
    IsFiniteMeasureOnCompacts.comap' volume NNReal.continuous_coe
      NNReal.isClosedEmbedding_coe.measurableEmbedding
  let : ν.IsOpenPosMeasure := nnreal_comap_isOpenPosMeasure
  have hdense : Dense {v | AEStronglyMeasurable (fun z => H z v) μ} :=
    Measure.dense_of_ae hmeas.prodMk_right
  intro v
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp (hdense v)
  apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => hs n)
  filter_upwards [hcont] with z hz
  exact (hz.tendsto v).comp hlim

/-- Momentum-gradient sections are measurable by directional difference quotients. -/
theorem aestronglyMeasurable_gradient_sections
    {Ω M : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {H : Ω → EuclideanSpace ℝ (Fin d) → M → ℝ}
    {D : Ω → EuclideanSpace ℝ (Fin d) → M → EuclideanSpace ℝ (Fin d)}
    (hmeas : ∀ p m, AEStronglyMeasurable (fun z => H z p m) μ)
    (hdiff : ∀ᵐ z ∂μ, ∀ p m, HasGradientAt (fun q => H z q m) (D z p m) p) :
    ∀ p m, AEStronglyMeasurable (fun z => D z p m) μ := by
  intro p m
  have hcoord : ∀ i : Fin d, AEStronglyMeasurable (fun z => D z p m i) μ := by
    intro i
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have ht : Tendsto t atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
      exact Filter.Eventually.of_forall fun n => by
        change 0 < 1 / ((n : ℝ) + 1)
        positivity
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => ((hmeas (p + t n • e) m).sub (hmeas p m)).const_mul (t n)⁻¹) ?_
    filter_upwards [hdiff] with z hz
    have hline : HasDerivAt (fun s : ℝ => p + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
    have hH : HasDerivAt (fun s : ℝ => H z (p + s • e) m) (D z p m i) 0 := by
      convert (hz p m).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp) using 1 <;>
        simp [Function.comp_def, e, InnerProductSpace.toDual_apply_apply,
          EuclideanSpace.inner_single_right]
    simpa only [Function.comp_def, zero_add, zero_smul, add_zero, smul_eq_mul, Pi.sub_apply] using
      hH.tendsto_slope_zero_right.comp ht
  have hpi : AEStronglyMeasurable (fun z i => D z p m i) μ :=
    (aemeasurable_pi_iff.mpr fun i => (hcoord i).aemeasurable).aestronglyMeasurable
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp_aestronglyMeasurable hpi

/-- Vector-valued a.e. Caratheodory composition; no measure finiteness is needed. -/
theorem aestronglyMeasurable_nemytskii_euclidean
    {Ω P : Type*} [MeasurableSpace Ω] [TopologicalSpace P] {μ : Measure Ω}
    {d : ℕ} {F : Ω → P → EuclideanSpace ℝ (Fin d)}
    (hmeas : ∀ v, AEStronglyMeasurable (fun z => F z v) μ)
    (hcont : ∀ᵐ z ∂μ, Continuous (F z))
    {u : Ω → P} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun z => F z (u z)) μ := by
  have hcoord : ∀ i : Fin d, AEStronglyMeasurable (fun z => F z (u z) i) μ := by
    intro i
    refine aestronglyMeasurable_nemytskii (H := fun z v => F z v i)
      (fun v => ?_) ?_ hu
    · exact ((continuous_apply i).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))).comp_aestronglyMeasurable (hmeas v)
    · filter_upwards [hcont] with z hz
      exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).comp hz)
  have hpi : AEStronglyMeasurable (fun z i => F z (u z) i) μ :=
    (aemeasurable_pi_iff.mpr fun i => (hcoord i).aemeasurable).aestronglyMeasurable
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp_aestronglyMeasurable hpi

end AnalysisBase.Lp
