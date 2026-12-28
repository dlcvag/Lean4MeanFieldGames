/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderLinear
import AnalysisBase.BoundedVariation.CylinderTimeGreen

/-!
# Periodic `C¹` test functions are anisotropic bounded variation

A classical periodic `C¹` function `φ` on the cylinder has the anisotropic BV relation with spatial
gradient `Dφ`, time measure `φ_t dz` (a signed measure with density), and averaged traces
`φ(0,·)`, `φ(T,·)`.

* `AnalysisBase.BoundedVariation.hasAnisotropicBV_c1`.
* `AnalysisBase.BoundedVariation.hasTimeTraces_c1`.
* `AnalysisBase.BoundedVariation.timeDeriv_eq_zero_of_timeIndependent`: a time-independent test
  has zero time derivative, so its time measure is `0` (`withDensityᵥ_zero`).

These lemmas are new and need the owner's approval before they are used by a challenge.
-/

set_option autoImplicit false

open MeasureTheory Filter Set AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderGreen
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ} {T : ℝ}

/-- A vector field with integrable components is integrable. -/
theorem integrable_toLp_of_forall {μ : Measure (ℝ × UnitAddTorus (Fin d))}
    {f : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable
      (fun z => (WithLp.toLp 2 (fun i : Fin d => f i z) : EuclideanSpace ℝ (Fin d))) μ := by
  have : (fun z => (WithLp.toLp 2 (fun i : Fin d => f i z) : EuclideanSpace ℝ (Fin d))) =
      fun z => ∑ i : Fin d, (f i z) • EuclideanSpace.single i (1 : ℝ) := by
    funext z
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact integrable_finsetSum _ fun i _ => (hf i).smul_const _

/-- A test that does not depend on time has zero time derivative. -/
theorem timeDeriv_eq_zero_of_timeIndependent {φ : C1PeriodicTest d}
    (h : ∀ t x, φ (t, x) = φ (0, x)) : φ.timeDeriv = 0 := by
  funext z
  have h1 := φ.hasDerivAt_time z.2 z.1
  have h2 : HasDerivAt (fun s => φ.toCylinder (s, z.2)) 0 z.1 := by
    have : (fun s => φ.toCylinder (s, z.2)) = fun _ => φ.toCylinder (0, z.2) := by
      funext s
      exact h _ _
    rw [this]
    exact hasDerivAt_const _ _
  exact h1.unique h2

/-- **A periodic `C¹` test is anisotropic BV**, with time measure `φ_t dz`. -/
theorem hasAnisotropicBV_c1 (hT : 0 < T) (φ : C1PeriodicTest d) :
    HasAnisotropicBV T φ.toCylinder
      (fun z => (WithLp.toLp 2 (fun i : Fin d => φ.spaceDeriv i z) : EuclideanSpace ℝ (Fin d)))
      ((cylinderMeasure d T).withDensityᵥ φ.timeDeriv) := by
  have hdt : Integrable φ.timeDeriv (cylinderMeasure d T) :=
    (φ.timeDeriv_memLp_top T).integrable le_top
  refine ⟨hT, (φ.toCylinder_memLp_top T).integrable le_top,
    integrable_toLp_of_forall fun i => (φ.spaceDeriv_memLp_top T i).integrable le_top, ?_, ?_,
    fun i => hasWeakSpaceDeriv_c1 T φ i⟩
  · rw [Measure.variation_withDensityᵥ hdt]
    have hm : MeasurableSet (openCylinder d T)ᶜ :=
      (measurableSet_Ioo.prod MeasurableSet.univ).compl
    rw [withDensity_apply _ hm,
      Measure.restrict_eq_zero.mpr (cylinderMeasure_compl_openCylinder d T)]
    simp
  · intro ψ hψ
    obtain ⟨-, -, hweak⟩ := hasWeakTimeDeriv_c1 hT.le φ
    obtain ⟨C, hC⟩ := exists_ae_bound_of_memLp_top (ψ.toCylinder_memLp_top T)
    obtain ⟨C', hC'⟩ := exists_ae_bound_of_memLp_top (ψ.timeDeriv_memLp_top T)
    have hI := integrable_withDensityᵥ_bounded hdt
      (ψ.toCylinder_memLp_top T).aestronglyMeasurable hC
    refine ⟨hI, ((φ.toCylinder_memLp_top T).integrable le_top).mul_bdd
      (ψ.timeDeriv_memLp_top T).aestronglyMeasurable hC', ?_⟩
    rw [integral_withDensityᵥ_bounded hdt (ψ.toCylinder_memLp_top T).aestronglyMeasurable hC]
    have := hweak ψ hψ
    simpa [mul_comm] using this

/-- **Averaged traces of a periodic `C¹` test** are its slices at the two time faces. -/
theorem hasTimeTraces_c1 (hT : 0 < T) (φ : C1PeriodicTest d) :
    HasTimeTraces T φ.toCylinder (fun x => φ.toCylinder (0, x)) (fun x => φ.toCylinder (T, x)) := by
  refine ⟨hT, (φ.toCylinder_memLp_top T).integrable le_top,
    (φ.slice_memLp_top 0).integrable le_top, (φ.slice_memLp_top T).integrable le_top, ?_, ?_⟩
  · refine tendsto_average_of_small (S := fun r => Ioo 0 r)
      (fun t => integral_nonneg fun x => abs_nonneg _)
      (fun r hr => by simp [Measure.real, Real.volume_Ioo, hr.le]) ?_
      (fun r _ => by simp [Real.volume_Ioo])
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := test_modulus φ (T := T) (t0 := 0) ⟨le_rfl, hT.le⟩ hε
    refine ⟨min δ T, lt_min hδ hT, fun r hr hrδ => ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htT : t ∈ Icc 0 T := ⟨ht.1.le, (ht.2.trans (hrδ.trans_le (min_le_right _ _))).le⟩
    have htd : |t - 0| < δ := by
      rw [sub_zero, abs_of_pos ht.1]
      exact ht.2.trans (hrδ.trans_le (min_le_left _ _))
    calc ∫ x, |φ.toCylinder (t, x) - φ.toCylinder (0, x)| ∂torusMeasure d
        ≤ ∫ x, ε ∂torusMeasure d :=
          integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
            (integrable_const _) (Eventually.of_forall fun x => hδ' t htT htd x)
      _ = ε := by simp
  · refine tendsto_average_of_small (S := fun r => Ioo (T - r) T)
      (fun t => integral_nonneg fun x => abs_nonneg _)
      (fun r hr => by simp [Measure.real, Real.volume_Ioo, hr.le]) ?_
      (fun r _ => by simp [Real.volume_Ioo])
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := test_modulus φ (T := T) (t0 := T) ⟨hT.le, le_rfl⟩ hε
    refine ⟨min δ T, lt_min hδ hT, fun r hr hrδ => ?_⟩
    have hrT : r < T := hrδ.trans_le (min_le_right _ _)
    have hrd : r < δ := hrδ.trans_le (min_le_left _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htT : t ∈ Icc 0 T := ⟨by linarith [ht.1], ht.2.le⟩
    have htd : |t - T| < δ := by
      rw [abs_of_neg (by linarith [ht.2])]
      linarith [ht.1]
    calc ∫ x, |φ.toCylinder (t, x) - φ.toCylinder (T, x)| ∂torusMeasure d
        ≤ ∫ x, ε ∂torusMeasure d :=
          integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
            (integrable_const _) (Eventually.of_forall fun x => hδ' t htT htd x)
      _ = ε := by simp

end

end AnalysisBase.BoundedVariation
