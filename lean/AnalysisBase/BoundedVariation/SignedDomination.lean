/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Domination of a signed measure by an `Lᵖ` density

If a finite signed measure `σ` is dominated by `μ.withDensityᵥ f` for a nonnegative `f ∈ Lᵖ(μ)`,
then its positive Jordan part has an `Lᵖ` density `h` with `0 ≤ h ≤ f` almost everywhere.
Domination of `σ` by a nonnegative measure only constrains the positive part: the negative
Jordan part is unconstrained.

* `AnalysisBase.BoundedVariation.posPart_le_of_le_withDensityᵥ`: the positive Jordan part is
  dominated, as a measure, by `μ.withDensity (ofReal f)`.
* `AnalysisBase.BoundedVariation.positive_density_of_domination`: the Radon–Nikodym density.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal

namespace AnalysisBase.BoundedVariation

/-- The positive Jordan part of a signed measure dominated by `μ.withDensityᵥ f`, `f ≥ 0` almost
everywhere, is dominated by `μ.withDensity (ofReal ∘ f)`. -/
theorem posPart_le_of_le_withDensityᵥ {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {σ : SignedMeasure Ω} {f : Ω → ℝ} (hf : Integrable f μ)
    (hnonneg : ∀ᵐ z ∂μ, 0 ≤ f z) (hdom : σ ≤ μ.withDensityᵥ f) (A : Set Ω)
    (hA : MeasurableSet A) :
    σ.toJordanDecomposition.posPart A ≤ μ.withDensity (fun z => ENNReal.ofReal (f z)) A := by
  obtain ⟨i, hi₁, hi₂, hi₃, hpos, hneg⟩ := σ.toJordanDecomposition_spec
  have : IsFiniteMeasure (μ.withDensity (fun z => ENNReal.ofReal (f z))) :=
    isFiniteMeasure_withDensity_ofReal hf.2
  have h1 : σ (i ∩ A) ≤ ∫ z in i ∩ A, f z ∂μ := by
    have := hdom (i ∩ A) (hi₁.inter hA)
    rwa [withDensityᵥ_apply hf (hi₁.inter hA)] at this
  have h2 : (∫ z in i ∩ A, f z ∂μ) ≤ ∫ z in A, f z ∂μ :=
    setIntegral_mono_set hf.integrableOn (ae_restrict_of_ae hnonneg)
      (Filter.Eventually.of_forall inter_subset_right)
  have h3 : (∫ z in A, f z ∂μ) =
      (μ.withDensity (fun z => ENNReal.ofReal (f z))).real A := by
    rw [measureReal_def, withDensity_apply _ hA,
      integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hnonneg) hf.1.restrict]
  have h4 : (σ.toJordanDecomposition.posPart).real A ≤
      (μ.withDensity (fun z => ENNReal.ofReal (f z))).real A := by
    rw [hpos, SignedMeasure.toMeasureOfZeroLE_real_apply _ hi₂ hi₁ hA, ← h3]
    exact h1.trans h2
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp h4

/-- **Domination by an `Lᵖ` density.** If a finite signed measure is dominated by
`μ.withDensityᵥ f` with `f ≥ 0` in `Lᵖ(μ)`, `1 ≤ p`, then its positive Jordan part is
`μ.withDensity (ofReal ∘ h)` for some `h ∈ Lᵖ(μ)` with `0 ≤ h ≤ f` almost everywhere. -/
theorem positive_density_of_domination {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (σ : SignedMeasure Ω) (f : Ω → ℝ)
    (hf : MemLp f p μ) (hnonneg : ∀ᵐ z ∂μ, 0 ≤ f z)
    (hdom : σ ≤ μ.withDensityᵥ f) :
    ∃ h : Ω → ℝ, (∀ᵐ z ∂μ, 0 ≤ h z ∧ h z ≤ f z) ∧ MemLp h p μ ∧
      σ.toJordanDecomposition.posPart = μ.withDensity (fun z => ENNReal.ofReal (h z)) := by
  have hint : Integrable f μ := hf.integrable hp
  set P := σ.toJordanDecomposition.posPart with hP
  have hle : ∀ A, MeasurableSet A → P A ≤ μ.withDensity (fun z => ENNReal.ofReal (f z)) A :=
    fun A hA => posPart_le_of_le_withDensityᵥ hint hnonneg hdom A hA
  have hac : P ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hμA => ?_
    have := hle A hA
    rw [withDensity_apply _ hA, Measure.restrict_eq_zero.mpr hμA, lintegral_zero_measure] at this
    exact nonpos_iff_eq_zero.mp this
  have hden : μ.withDensity (P.rnDeriv μ) = P := Measure.withDensity_rnDeriv_eq P μ hac
  have hmeas : Measurable (P.rnDeriv μ) := Measure.measurable_rnDeriv P μ
  have hle_ae : P.rnDeriv μ ≤ᵐ[μ] fun z => ENNReal.ofReal (f z) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hmeas fun s hs _ => ?_
    have := hle s hs
    rwa [← hden, withDensity_apply _ hs, withDensity_apply _ hs] at this
  have hfin : ∀ᵐ z ∂μ, P.rnDeriv μ z < ⊤ :=
    hle_ae.mono fun z hz => lt_of_le_of_lt hz ENNReal.ofReal_lt_top
  refine ⟨fun z => (P.rnDeriv μ z).toReal, ?_, ?_, ?_⟩
  · filter_upwards [hle_ae, hnonneg] with z hz hz0
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    calc (P.rnDeriv μ z).toReal ≤ (ENNReal.ofReal (f z)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
      _ = f z := ENNReal.toReal_ofReal hz0
  · refine hf.mono hmeas.ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards [hle_ae, hnonneg] with z hz hz0
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hz0]
    calc (P.rnDeriv μ z).toReal ≤ (ENNReal.ofReal (f z)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
      _ = f z := ENNReal.toReal_ofReal hz0
  · refine hden.symm.trans (withDensity_congr_ae ?_)
    filter_upwards [hfin] with z hz
    exact (ENNReal.ofReal_toReal hz.ne).symm

end AnalysisBase.BoundedVariation
