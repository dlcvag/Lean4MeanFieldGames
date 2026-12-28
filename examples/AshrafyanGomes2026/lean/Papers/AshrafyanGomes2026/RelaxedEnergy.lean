/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.RelaxedBasic
import Papers.AshrafyanGomes2026.RelaxedRiesz
import Papers.AshrafyanGomes2026.RelaxedRepresent

/-!
# The Riesz representation of `TD²ψ` and `𝒥 = J` on `𝒜`

* `representsTD2_iff`: for `ψ ∈ W^{1,1}(Ω)`, the supremum `|TD²ψ|(Ω)` is finite exactly when a
  finite vector measure represents `TD²ψ`; the measure is unique and its mass is `|TD²ψ|(Ω)`
  (`CONVENTIONS.md`, the Riesz representation theorem). The work is in `RelaxedRepresent`.
* `energyB_eq_energyA` (line 1160 of `main_lipschitz_final.tex`): on `𝒜` the relaxed energy
  `𝒥[ψ] = π⁻¹ |TD²ψ|(Ω)` is the dense energy `J[ψ] = π⁻¹ ∫_Ω |TD²ψ|`. Here the paper identifies
  `|TD²ψ|(Ω)` with `∫_Ω |TD²ψ|` when `TD²ψ ∈ L¹`; the proof is that the measure `g dx` represents
  `TD²ψ`, so by uniqueness its mass, `∫_Ω |g|`, is `|TD²ψ|(Ω)`.
-/

noncomputable section

namespace CrowdCollision

open Real Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff

/-- **The reading of `TD²ψ ∈ 𝓜(Ω; ℝ²)`** (`CONVENTIONS.md`): for `ψ ∈ W^{1,1}(Ω)`, the supremum
`|TD²ψ|(Ω)` is finite exactly when a finite vector measure represents `TD²ψ`; that measure is
unique, and its total variation is `|TD²ψ|(Ω)` (the Riesz representation theorem). -/
theorem representsTD2_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ : ℝ × ℝ → ℝ} (hψ : MemW11 Ω ψ) :
    (TD2Variation Ω ψ < ⊤ ↔ ∃ μ, RepresentsTD2 Ω ψ μ) ∧
    (∀ μ, RepresentsTD2 Ω ψ μ → μ.variation Set.univ = TD2Variation Ω ψ) ∧
    ∀ μ ν, RepresentsTD2 Ω ψ μ → RepresentsTD2 Ω ψ ν → μ = ν := by
  refine ⟨⟨fun h => ?_, fun ⟨μ, hμ⟩ => ?_⟩, fun μ hμ => ?_, fun μ ν hμ hν => ?_⟩
  · obtain ⟨μ, hμ, -⟩ := Relaxed.exists_represents hΩ hψ.1 h
    exact ⟨μ, hμ⟩
  · exact (Relaxed.TD2Variation_le_of_represents hμ).trans_lt hμ.1
  · exact Relaxed.represents_variation_eq hΩ hψ.1 hμ
  · exact Relaxed.represents_unique hΩ hμ hν

namespace Relaxed

variable {Ω : Set (ℝ × ℝ)}

/-- The vector measure `g dx` on `Ω`, for a field `g = (g₁, g₂)`. -/
def densityMeasure (Ω : Set (ℝ × ℝ)) (g₁ g₂ : ℝ × ℝ → ℝ) : VectorMeasure (ℝ × ℝ) Plane :=
  (volume.restrict Ω).withDensityᵥ (fld g₁ g₂)

theorem integrable_fld {g₁ g₂ : ℝ × ℝ → ℝ} (h₁ : IntegrableOn g₁ Ω) (h₂ : IntegrableOn g₂ Ω) :
    Integrable (fld g₁ g₂) (volume.restrict Ω) :=
  (h₁.smul_const _).add (h₂.smul_const _)

theorem variation_densityMeasure {g₁ g₂ : ℝ × ℝ → ℝ} (h₁ : IntegrableOn g₁ Ω)
    (h₂ : IntegrableOn g₂ Ω) (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) :
    (densityMeasure Ω g₁ g₂).variation s =
      ∫⁻ x in s, ‖fld g₁ g₂ x‖ₑ ∂(volume.restrict Ω) := by
  unfold densityMeasure
  rw [Measure.variation_withDensityᵥ (integrable_fld h₁ h₂), withDensity_apply _ hs]

theorem measurePairing_densityMeasure {g₁ g₂ Φ₁ Φ₂ : ℝ × ℝ → ℝ} (h₁ : IntegrableOn g₁ Ω)
    (h₂ : IntegrableOn g₂ Ω) (hΦ₁ : IsTestFn Ω Φ₁) (hΦ₂ : IsTestFn Ω Φ₂) :
    measurePairing (densityMeasure Ω g₁ g₂) Φ₁ Φ₂ = ∫ p in Ω, (g₁ p * Φ₁ p + g₂ p * Φ₂ p) := by
  have hv := integrable_fld h₁ h₂
  have key : ∀ Φ, IsTestFn Ω Φ → ∀ i : Fin 2,
      (∫ᵛ x, Φ x ∂•(densityMeasure Ω g₁ g₂)) i =
        ∫ p in Ω, Φ p * fld g₁ g₂ p i := by
    intro Φ hΦ i
    obtain ⟨C, hC⟩ := tf_bounded hΦ
    have hi : Integrable (fun x => Φ x • fld g₁ g₂ x) (volume.restrict Ω) :=
      hv.bdd_smul C hΦ.1.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by simpa using hC x)
    unfold densityMeasure
    rw [AnalysisBase.FunctionalAnalysis.integral_withDensity_vector (volume.restrict Ω)
      (fld g₁ g₂) hv Φ hΦ.1.continuous.measurable ⟨C, fun x => by simpa using hC x⟩]
    calc (∫ x in Ω, Φ x • fld g₁ g₂ x) i = ∫ x in Ω, (Φ x • fld g₁ g₂ x) i :=
          ((EuclideanSpace.proj i).integral_comp_comm hi).symm
      _ = ∫ p in Ω, Φ p * fld g₁ g₂ p i := by simp
  unfold measurePairing
  rw [key Φ₁ hΦ₁ 0, key Φ₂ hΦ₂ 1]
  simp only [fld_zero, fld_one]
  rw [← integral_add ((tf_integrableOn_mul hΦ₁ h₁).congr (ae_of_all _ fun p => by ring))
    ((tf_integrableOn_mul hΦ₂ h₂).congr (ae_of_all _ fun p => by ring))]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only
  ring

end Relaxed

/-- **Section 5.1**, line 1160: on `𝒜` the relaxed energy is the dense energy, `𝒥[ψ] = J[ψ]`. -/
theorem energyB_eq_energyA {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ}
    (hψ : ψ ∈ classA Ω ψb) : energyB Ω ψ = ENNReal.ofReal (energyA Ω ψ) := by
  obtain ⟨hW, hd, -⟩ := hψ
  have h : ∃ g : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ), HasTD2Density Ω ψ g.1 g.2 := by
    obtain ⟨g₁, g₂, hg⟩ := hd
    exact ⟨(g₁, g₂), hg⟩
  obtain ⟨h₁, h₂, hpair⟩ : HasTD2Density Ω ψ (Classical.choose h).1 (Classical.choose h).2 :=
    Classical.choose_spec h
  set g := Classical.choose h with hg
  let μ := Relaxed.densityMeasure Ω g.1 g.2
  have hv := Relaxed.integrable_fld h₁ h₂
  have hfin : μ.variation Set.univ < ⊤ := by
    rw [Relaxed.variation_densityMeasure h₁ h₂ _ MeasurableSet.univ, Measure.restrict_univ]
    exact hv.hasFiniteIntegral
  have hrep : RepresentsTD2 Ω ψ μ := by
    refine ⟨hfin, ?_, fun Φ₁ Φ₂ hΦ₁ hΦ₂ => ?_⟩
    · rw [Relaxed.variation_densityMeasure h₁ h₂ _ hΩ.measurableSet.compl]
      refine setLIntegral_measure_zero _ _ ?_
      rw [Measure.restrict_apply hΩ.measurableSet.compl]
      simp
    · rw [hpair Φ₁ Φ₂ hΦ₁ hΦ₂, Relaxed.measurePairing_densityMeasure h₁ h₂ hΦ₁ hΦ₂]
  have hvar : TD2Variation Ω ψ = ENNReal.ofReal (∫ p in Ω, √(g.1 p ^ 2 + g.2 p ^ 2)) := by
    rw [← (representsTD2_iff hΩ hW).2.1 μ hrep,
      Relaxed.variation_densityMeasure h₁ h₂ _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_norm_eq_lintegral_enorm hv]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rw [← Real.sqrt_sq (norm_nonneg (Relaxed.fld g.1 g.2 p)), Relaxed.norm_fld_sq]
  rw [energyB, hvar, energyA, dif_pos h, ← hg, ← ENNReal.ofReal_mul (by positivity)]

end CrowdCollision
