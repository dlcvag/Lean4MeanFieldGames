/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceCutoffPairing
import AnalysisBase.BoundedVariation.DeformationTraceBound

/-! # The mass of the strain of a cutoff field

For `u` with symmetric gradient `ε` on `Ω` and `η` smooth with compact support, the strain
`cutoffStrain Ω η u ε = η ε + ½ (uᵢ ∂ⱼη + uⱼ ∂ᵢη) dx` of `η u` has total mass at most
`K₁ ∑ᵢⱼ |εᵢⱼ| + K₂ ∫_Ω |u|`, with `K₁` and `K₂` depending on `η` only. This is the cutoff estimate
at the level of measures.

* `variation_withDensity_lsmul_le`: `|η σ|(ℝ^d) ≤ B |σ|(ℝ^d)` if `|η| ≤ B`.
* `exists_strainMass_cutoffStrain_le`: the estimate.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- The mass of a signed measure with a bounded density. -/
theorem variation_withDensity_lsmul_le {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X)
    {f : X → ℝ} {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) :
    (VectorMeasure.withDensity σ f (ContinuousLinearMap.lsmul ℝ ℝ)).variation univ ≤
      ENNReal.ofReal B * σ.variation univ := by
  have h1 := Measure.le_iff'.1 (VectorMeasure.variation_WithDensity_le (μ := σ) (f := f)
    (B := ContinuousLinearMap.lsmul ℝ ℝ)) univ
  have h2 : (σ.transpose (ContinuousLinearMap.lsmul ℝ ℝ)).variation = σ.variation :=
    VectorMeasure.variation_transpose_eq (μ := σ) (B := ContinuousLinearMap.lsmul ℝ ℝ)
      (fun x y => by simp)
  rw [h2, MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  refine h1.trans ?_
  calc ∫⁻ x, ‖f x‖ₑ ∂σ.variation ≤ ∫⁻ _x, ENNReal.ofReal B ∂σ.variation :=
        lintegral_mono fun x => by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hB x)
    _ = ENNReal.ofReal B * σ.variation univ := by rw [lintegral_const]

/-- **The mass of the strain of a cutoff field.** -/
theorem exists_strainMass_cutoffStrain_le {η : E d → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ {Ω : Set (E d)} {u : E d → E d}
      {ε : Fin d → Fin d → SignedMeasure (E d)}, HasBDDerivative Ω u ε → IsOpen Ω →
        strainMass (cutoffStrain Ω η u ε) ≤ K₁ * strainMass ε + K₂ * ∫ x in Ω, ‖u x‖ := by
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  obtain ⟨Bη, hBη⟩ := hη.continuous.norm.bounded_above_of_compact_support hηc.norm
  have hBη' : ∀ x, ‖η x‖ ≤ max Bη 0 := fun x =>
    le_trans (by simpa using hBη x) (le_max_left _ _)
  have hdm : ∀ j, Measurable (coordDeriv η j) := fun j =>
    (continuous_coordDeriv_of_contDiff hη1 j).measurable
  choose Bd hBd0 hBd using fun j => exists_bound_coordDeriv hη hηc j
  set Kd : ℝ := ∑ j, Bd j with hKd
  have hKd0 : 0 ≤ Kd := Finset.sum_nonneg fun j _ => hBd0 j
  have hBdK : ∀ j, Bd j ≤ Kd := fun j =>
    Finset.single_le_sum (f := Bd) (fun k _ => hBd0 k) (Finset.mem_univ j)
  refine ⟨max Bη 0, (d : ℝ) ^ 2 * Kd, le_max_right _ _, by positivity, ?_⟩
  intro Ω u ε hε hΩ
  set K := tsupport η with hK
  have hKc : IsCompact K := hηc
  have hfin : volume (Ω ∩ K) < ⊤ := (measure_mono inter_subset_right).trans_lt hKc.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω ∩ K)) := ⟨by simpa using hfin⟩
  have hu1 := hε.1
  have hgint : ∀ i j, Integrable (cutoffGradient η u i j) (volume.restrict (Ω ∩ K)) := by
    intro i j
    have hΩint : Integrable u (volume.restrict (Ω ∩ K)) := hu1.mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)
    have h1 := integrable_component_mul hΩint i (hdm j) (hBd j)
    have h2 := integrable_component_mul hΩint j (hdm i) (hBd i)
    exact (h1.add h2).div_const 2
  have hgb : ∀ i j x, ‖cutoffGradient η u i j x‖ ≤ Kd * ‖u x‖ := by
    intro i j x
    unfold cutoffGradient
    have hui : |u x i| ≤ ‖u x‖ := by simpa using PiLp.norm_apply_le (u x) i
    have huj : |u x j| ≤ ‖u x‖ := by simpa using PiLp.norm_apply_le (u x) j
    have hdj := (hBd j x).trans (hBdK j)
    have hdi := (hBd i x).trans (hBdK i)
    rw [Real.norm_eq_abs, abs_div, abs_two]
    have : |u x i * coordDeriv η j x + u x j * coordDeriv η i x| ≤ 2 * (Kd * ‖u x‖) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [mul_le_mul hui hdj (abs_nonneg _) (norm_nonneg _),
        mul_le_mul huj hdi (abs_nonneg _) (norm_nonneg _)]
    linarith
  have hij : ∀ i j, ((cutoffStrain Ω η u ε i j).variation univ).toReal ≤
      max Bη 0 * ((ε i j).variation univ).toReal + Kd * ∫ x in Ω, ‖u x‖ := by
    intro i j
    have h1 : (cutoffStrain Ω η u ε i j).variation univ ≤
        ENNReal.ofReal (max Bη 0) * (ε i j).variation univ +
          ENNReal.ofReal (Kd * ∫ x in Ω, ‖u x‖) := by
      unfold cutoffStrain
      refine (Measure.le_iff'.1 VectorMeasure.variation_add_le univ).trans ?_
      rw [Measure.add_apply]
      refine add_le_add (variation_withDensity_lsmul_le _ hBη') ?_
      rw [Measure.variation_withDensityᵥ (hgint i j), MeasureTheory.withDensity_apply _
        MeasurableSet.univ, Measure.restrict_univ]
      have h3 : ∫⁻ x, ‖cutoffGradient η u i j x‖ₑ ∂(volume.restrict (Ω ∩ K)) =
          ENNReal.ofReal (∫ x in Ω ∩ K, ‖cutoffGradient η u i j x‖) :=
        (ofReal_integral_norm_eq_lintegral_enorm (hgint i j)).symm
      rw [h3]
      refine ENNReal.ofReal_le_ofReal ?_
      have hui : Integrable (fun x => ‖u x‖) (volume.restrict Ω) := hu1.norm
      calc ∫ x in Ω ∩ K, ‖cutoffGradient η u i j x‖ ≤ ∫ x in Ω ∩ K, Kd * ‖u x‖ :=
            integral_mono (hgint i j).norm
              ((hui.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).const_mul _)
              (hgb i j)
        _ ≤ ∫ x in Ω, Kd * ‖u x‖ :=
            setIntegral_mono_set (hui.const_mul _) (ae_of_all _ fun x => by positivity)
              (ae_of_all _ inter_subset_left)
        _ = Kd * ∫ x in Ω, ‖u x‖ := integral_const_mul _ _
    have h2 : ENNReal.ofReal (max Bη 0) * (ε i j).variation univ +
        ENNReal.ofReal (Kd * ∫ x in Ω, ‖u x‖) ≠ ⊤ := by
      have := isFiniteMeasure_variation_signed (ε i j)
      exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
        ENNReal.ofReal_ne_top⟩
    have h4 := ENNReal.toReal_mono h2 h1
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (by have := isFiniteMeasure_variation_signed (ε i j); exact measure_ne_top _ _))
      ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right _ _),
      ENNReal.toReal_ofReal (mul_nonneg hKd0 (setIntegral_nonneg hΩ.measurableSet
        fun _ _ => norm_nonneg _))] at h4
    exact h4
  unfold strainMass
  calc ∑ i, ∑ j, ((cutoffStrain Ω η u ε i j).variation univ).toReal
      ≤ ∑ i, ∑ j, (max Bη 0 * ((ε i j).variation univ).toReal + Kd * ∫ x in Ω, ‖u x‖) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hij i j
    _ = max Bη 0 * ∑ i, ∑ j, ((ε i j).variation univ).toReal +
          (d : ℝ) ^ 2 * Kd * ∫ x in Ω, ‖u x‖ := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

end

end AnalysisBase.BoundedVariation
