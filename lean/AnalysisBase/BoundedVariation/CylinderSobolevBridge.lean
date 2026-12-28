/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderAnisotropic
import AnalysisBase.BoundedVariation.WithDensityIntegral
import AnalysisBase.Sobolev.CylinderTraceTheorem

/-!
# The cylinder Sobolev graph is anisotropic BV with the same traces

Every element of `SobolevGraph d T p` (`1 ≤ p ≤ ∞`) satisfies `HasAnisotropicBV`, with time
measure `(cylinderMeasure d T).withDensityᵥ (∂ₜ u)` and spatial gradient the Sobolev gradient, and
has `HasTimeTraces` with the native Sobolev initial and terminal traces.

* `AnalysisBase.BoundedVariation.sobolev_to_anisotropic`: the bridge.
-/

set_option autoImplicit false

open MeasureTheory Filter Set AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTrace AnalysisBase.Sobolev.CylinderTraceTheorem
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

theorem exists_ae_bound_of_memLp_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (h : MemLp f ⊤ μ) : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  refine ⟨(eLpNormEssSup f μ).toReal, ?_⟩
  have hfin : eLpNormEssSup f μ ≠ ⊤ := by
    have := h.eLpNorm_ne_top
    rwa [eLpNorm_exponent_top h.aestronglyMeasurable] at this
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [← ofReal_norm] at hx
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hx

/-- The averages of a family of nonnegative functions that are uniformly small near an end
point tend to zero. -/
theorem tendsto_average_of_small {S : ℝ → Set ℝ} {G : ℝ → ℝ}
    (hG0 : ∀ t, 0 ≤ G t) (hS : ∀ r, 0 < r → volume.real (S r) = r)
    (hsmall : ∀ ε > 0, ∃ δ > 0, ∀ r, 0 < r → r < δ → ∀ᵐ t ∂volume.restrict (S r), G t ≤ ε)
    (hfin : ∀ r, 0 < r → volume (S r) < ⊤) :
    Tendsto (fun r : ℝ => r⁻¹ * ∫ t in S r, G t) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hsmall (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun r hr hrδ => ?_⟩
  have hr0 : 0 < r := hr
  have hrd : r < δ := by simpa [Real.dist_eq, abs_of_pos hr0] using hrδ
  have hb : ‖∫ t in S r, G t‖ ≤ ε / 2 * r := by
    have := norm_setIntegral_le_of_norm_le_const_ae (μ := volume) (s := S r) (f := G)
      (C := ε / 2) (hfin r hr0) ((h r hr0 hrd).mono fun t ht => by
        rw [Real.norm_of_nonneg (hG0 t)]; exact ht)
    rwa [hS r hr0] at this
  have hnn : 0 ≤ ∫ t in S r, G t := integral_nonneg hG0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hr0.le) hnn)]
  rw [Real.norm_of_nonneg hnn] at hb
  calc r⁻¹ * ∫ t in S r, G t ≤ r⁻¹ * (ε / 2 * r) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hr0.le)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

theorem integral_norm_le_norm_spatialLp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : SpatialLp d p) :
    ∫ x, ‖h x‖ ∂torusMeasure d ≤ ‖h‖ := by
  have h1 : eLpNorm h 1 (torusMeasure d) ≤ eLpNorm h p (torusMeasure d) :=
    eLpNorm_le_eLpNorm_of_exponent_le Fact.out
  rw [integral_norm_eq_lintegral_enorm (Lp.memLp h).aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm (Lp.memLp h).aestronglyMeasurable, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top h) h1

/-- **Averaged traces of a Sobolev function.** -/
theorem sobolev_hasTimeTraces {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) :
    HasTimeTraces T (u.1 none) (initialTrace hT p u) (terminalTrace hT p u) := by
  obtain ⟨hcont, hae⟩ := isTimeRepresentative_sobolevTimeRep hT u
  have hp1 : 1 ≤ p := Fact.out
  have key : ∀ s ∈ Icc 0 T, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∫ x, |(u.1 none) (t, x) - (sobolevTimeRep hT.le u s) x| ∂torusMeasure d ≤
        ‖sobolevTimeRep hT.le u t - sobolevTimeRep hT.le u s‖ := by
    intro s _
    filter_upwards [hae] with t ht
    have h1 : (fun x => |(u.1 none) (t, x) - (sobolevTimeRep hT.le u s) x|) =ᵐ[torusMeasure d]
        fun x => ‖(sobolevTimeRep hT.le u t - sobolevTimeRep hT.le u s) x‖ := by
      filter_upwards [ht, Lp.coeFn_sub (sobolevTimeRep hT.le u t) (sobolevTimeRep hT.le u s)]
        with x hx1 hx2
      rw [hx2, Pi.sub_apply, Real.norm_eq_abs]
      rw [hx1]
    rw [integral_congr_ae h1]
    exact integral_norm_le_norm_spatialLp _
  refine ⟨hT, (Lp.memLp _).integrable hp1, (Lp.memLp _).integrable hp1,
    (Lp.memLp _).integrable hp1, ?_, ?_⟩
  · refine tendsto_average_of_small (S := fun r => Ioo 0 r)
      (fun t => integral_nonneg fun x => abs_nonneg _)
      (fun r hr => by simp [Measure.real, Real.volume_Ioo, hr.le]) ?_
      (fun r _ => by simp [Real.volume_Ioo])
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.mp
      (hcont 0 ⟨le_rfl, hT.le⟩) ε hε
    refine ⟨min δ T, lt_min hδ hT, fun r hr hrδ => ?_⟩
    have hsub : Ioo 0 r ⊆ Ioo 0 T :=
      Ioo_subset_Ioo le_rfl (hrδ.trans_le (min_le_right _ _)).le
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub (key 0 ⟨le_rfl, hT.le⟩)
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with t ht1 ht2
    refine ht1.trans ?_
    have := hδ' (show t ∈ Icc 0 T from ⟨ht2.1.le, (ht2.2.trans_le
      (hrδ.le.trans (min_le_right _ _))).le⟩)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos ht2.1]
          exact ht2.2.trans (hrδ.trans_le (min_le_left _ _)))
    rw [dist_eq_norm] at this
    exact this.le
  · refine tendsto_average_of_small (S := fun r => Ioo (T - r) T)
      (fun t => integral_nonneg fun x => abs_nonneg _)
      (fun r hr => by simp [Measure.real, Real.volume_Ioo, hr.le]) ?_
      (fun r _ => by simp [Real.volume_Ioo])
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.mp
      (hcont T ⟨hT.le, le_rfl⟩) ε hε
    refine ⟨min δ T, lt_min hδ hT, fun r hr hrδ => ?_⟩
    have hrT : r < T := hrδ.trans_le (min_le_right _ _)
    have hsub : Ioo (T - r) T ⊆ Ioo 0 T :=
      Ioo_subset_Ioo (by linarith) le_rfl
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub (key T ⟨hT.le, le_rfl⟩)
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with t ht1 ht2
    refine ht1.trans ?_
    have := hδ' (show t ∈ Icc 0 T from ⟨by linarith [ht2.1], ht2.2.le⟩)
      (by rw [Real.dist_eq, abs_of_neg (by linarith [ht2.2])]
          have := hrδ.trans_le (min_le_left _ _)
          linarith [ht2.1])
    rw [dist_eq_norm] at this
    exact this.le

theorem integrable_sobolev_gradient {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) :
    Integrable (fun z => (WithLp.toLp 2 (fun i : Fin d => u.1 (some (some i)) z) :
      EuclideanSpace ℝ (Fin d))) (cylinderMeasure d T) := by
  have hi : ∀ i : Fin d, Integrable (fun z => u.1 (some (some i)) z) (cylinderMeasure d T) :=
    fun i => (Lp.memLp _).integrable Fact.out
  have : (fun z => (WithLp.toLp 2 (fun i : Fin d => u.1 (some (some i)) z) :
      EuclideanSpace ℝ (Fin d))) =
      fun z => ∑ i : Fin d, (u.1 (some (some i)) z) • EuclideanSpace.single i (1 : ℝ) := by
    funext z
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact integrable_finsetSum _ fun i _ => (hi i).smul_const _

theorem cylinderMeasure_compl_openCylinder (d : ℕ) (T : ℝ) :
    cylinderMeasure d T (openCylinder d T)ᶜ = 0 := by
  have : (openCylinder d T)ᶜ = (Ioo 0 T)ᶜ ×ˢ (univ : Set (UnitAddTorus (Fin d))) := by
    ext z
    simp [openCylinder]
  rw [this, cylinderMeasure, Measure.prod_prod,
    Measure.restrict_apply measurableSet_Ioo.compl]
  simp

/-- **The Sobolev graph embeds into anisotropic BV, with the same traces.** -/
theorem sobolev_to_anisotropic {d : ℕ} {T : ℝ} (hT : 0 < T)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : SobolevGraph d T p) :
    HasAnisotropicBV T (u.1 none)
      (fun z => WithLp.toLp 2 (fun i => u.1 (some (some i)) z))
      ((cylinderMeasure d T).withDensityᵥ (u.1 (some none))) ∧
    HasTimeTraces T (u.1 none) (initialTrace hT p u) (terminalTrace hT p u) := by
  refine ⟨?_, sobolev_hasTimeTraces hT p u⟩
  have hp1 : 1 ≤ p := Fact.out
  have hdt : Integrable (u.1 (some none)) (cylinderMeasure d T) := (Lp.memLp _).integrable hp1
  refine ⟨hT, (Lp.memLp _).integrable hp1, integrable_sobolev_gradient u, ?_, ?_, ?_⟩
  · rw [Measure.variation_withDensityᵥ hdt]
    have hm : MeasurableSet (openCylinder d T)ᶜ :=
      (measurableSet_Ioo.prod MeasurableSet.univ).compl
    rw [withDensity_apply _ hm,
      Measure.restrict_eq_zero.mpr (cylinderMeasure_compl_openCylinder d T)]
    simp
  · intro φ hφ
    obtain ⟨hw1, -, hweak⟩ := SobolevGraph.hasWeakTimeDeriv u
    obtain ⟨C, hC⟩ := exists_ae_bound_of_memLp_top (φ.toCylinder_memLp_top T)
    obtain ⟨C', hC'⟩ := exists_ae_bound_of_memLp_top (φ.timeDeriv_memLp_top T)
    have hI := integrable_withDensityᵥ_bounded hdt
      (φ.toCylinder_memLp_top T).aestronglyMeasurable hC
    refine ⟨hI, hw1.mul_bdd (φ.timeDeriv_memLp_top T).aestronglyMeasurable hC', ?_⟩
    rw [integral_withDensityᵥ_bounded hdt (φ.toCylinder_memLp_top T).aestronglyMeasurable hC]
    have := hweak φ hφ
    simpa [mul_comm] using this
  · intro i
    exact SobolevGraph.hasWeakSpaceDeriv u i

end

end AnalysisBase.BoundedVariation
