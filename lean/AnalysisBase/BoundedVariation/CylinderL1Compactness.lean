/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderAnisotropic
import AnalysisBase.BoundedVariation.BoxCompactness
import AnalysisBase.BoundedVariation.DerivativeInterface
import AnalysisBase.BoundedVariation.CylinderMeasureLimit

/-!
# `L¹` compactness for anisotropic BV on the cylinder

A sequence satisfying `HasAnisotropicBV`, with uniformly bounded `L¹` norm, `L¹` norm of the
spatial gradient and total variation of the time measure, has a subsequence converging in
`L¹(Q)`. By `anisotropic_memBV_cell` the lifts to the open Euclidean cell are bounded in BV, and
the box compactness theorem applies; the limit is transferred back to the cylinder.

* `AnalysisBase.BoundedVariation.exists_subseq_L1_limit`: the statement.
-/

set_option autoImplicit false

open MeasureTheory Filter Set AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderPeriodicExtension
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ} {T : ℝ}

theorem euclideanCylinderCell_eq_box (d : ℕ) (T : ℝ) :
    euclideanCylinderCell d T = {x : EuclideanSpace ℝ (Fin (d + 1)) | ∀ j,
      x j ∈ Ioo ((0 : EuclideanSpace ℝ (Fin (d + 1))) j)
        ((WithLp.toLp 2 (Fin.cons T (fun _ : Fin d => (1 : ℝ)) : Fin (d + 1) → ℝ) :
          EuclideanSpace ℝ (Fin (d + 1))) j)} := by
  ext x
  simp only [euclideanCylinderCell, mem_setOf_eq, Fin.forall_fin_succ]
  simp

theorem joinPoint_cylinderSection_cellMap {z : EuclideanSpace ℝ (Fin (d + 1))}
    (hz : z ∈ euclideanCylinderCell d T) :
    joinPoint d (cylinderSection d (cellMap z)) = z := by
  rw [cylinderSection_cellMap hz, joinPoint_splitPoint]

/-- The `L¹` norm of the cell lift is the `L¹` norm on the cylinder. -/
theorem integral_norm_cell {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hu : AEStronglyMeasurable u (cylinderMeasure d T)) :
    ∫ z in euclideanCylinderCell d T, ‖cellLift u z‖ = ∫ z, ‖u z‖ ∂cylinderMeasure d T :=
  integral_cell_comp T (H := fun w => ‖u w‖) hu.norm

/-- **`L¹` compactness on the cylinder.** -/
theorem exists_subseq_L1_limit (hT : 0 < T)
    (u : ℕ → ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : ℕ → ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : ℕ → SignedMeasure (ℝ × UnitAddTorus (Fin d)))
    (hBV : ∀ n, HasAnisotropicBV T (u n) (g n) (τ n)) {C : ℝ}
    (hu : ∀ n, ∫ z, ‖u n z‖ ∂cylinderMeasure d T ≤ C)
    (hg : ∀ n, ∫ z, ‖g n z‖ ∂cylinderMeasure d T ≤ C)
    (hτ : ∀ n, ((τ n).variation univ).toReal ≤ C) :
    ∃ (k : ℕ → ℕ) (v : ℝ × UnitAddTorus (Fin d) → ℝ), StrictMono k ∧ Measurable v ∧
      Integrable v (cylinderMeasure d T) ∧
      Tendsto (fun n => ∫ z, |u (k n) z - v z| ∂cylinderMeasure d T) atTop (𝓝 0) := by
  have hC : 0 ≤ C := (integral_nonneg fun z => norm_nonneg _).trans (hu 0)
  have hmeasΩ := measurableSet_euclideanCylinderCell d T
  have hbox := euclideanCylinderCell_eq_box d T
  -- the bounded sequence of cell lifts
  have hcell := fun n => anisotropic_memBV_cell (u n) (g n) (τ n) (hBV n)
  have hfin : ∀ n, (τ n).variation univ ≠ ⊤ := fun n => measure_ne_top _ _
  have hbnd : (⨆ n, (eLpNorm (cellLift (u n)) 1
        (volume.restrict (euclideanCylinderCell d T)) +
      variation (euclideanCylinderCell d T) (cellLift (u n)))) < ⊤ := by
    refine lt_of_le_of_lt (iSup_le fun n => ?_)
      (show ENNReal.ofReal C + (ENNReal.ofReal C + ENNReal.ofReal C) < ⊤ by
        simp [ENNReal.add_lt_top])
    have hint := (hBV n).2.1
    have h1 : eLpNorm (cellLift (u n)) 1 (volume.restrict (euclideanCylinderCell d T)) ≤
        ENNReal.ofReal C := by
      have hI : Integrable (cellLift (u n)) (volume.restrict (euclideanCylinderCell d T)) :=
        (hcell n).1.1
      rw [eLpNorm_one_eq_lintegral_enorm hI.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm hI,
        integral_norm_cell hint.aestronglyMeasurable]
      exact ENNReal.ofReal_le_ofReal (hu n)
    have h2 : variation (euclideanCylinderCell d T) (cellLift (u n)) ≤
        ENNReal.ofReal C + ENNReal.ofReal C := by
      refine (hcell n).2.trans (add_le_add ?_ (ENNReal.ofReal_le_ofReal (hg n)))
      rw [← ENNReal.ofReal_toReal (hfin n)]
      exact ENNReal.ofReal_le_ofReal (hτ n)
    exact add_le_add h1 h2
  have key := bv_box_compactness (d := d + 1) (a := 0)
    (b := (WithLp.toLp 2 (Fin.cons T (fun _ : Fin d => (1 : ℝ)) : Fin (d + 1) → ℝ) :
      EuclideanSpace ℝ (Fin (d + 1))))
    (u := fun n => cellLift (u n))
    (by rw [← hbox]; exact fun n => (hcell n).1) (by rw [← hbox]; exact hbnd)
  rw [← hbox] at key
  obtain ⟨vc, φ, hφ, hvc, hconv, -⟩ := key
  have hvcI : Integrable vc (volume.restrict (euclideanCylinderCell d T)) := hvc.1
  set V : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := hvcI.1.mk vc with hV
  have hVm : Measurable V := hvcI.1.stronglyMeasurable_mk.measurable
  have hVae : vc =ᵐ[volume.restrict (euclideanCylinderCell d T)] V := hvcI.1.ae_eq_mk
  have hVI : Integrable V (volume.restrict (euclideanCylinderCell d T)) := hvcI.congr hVae
  let v : ℝ × UnitAddTorus (Fin d) → ℝ := fun w => V (joinPoint d (cylinderSection d w))
  have hvm : Measurable v :=
    hVm.comp ((joinPoint d).continuous.measurable.comp (cylinderSection_measurable d))
  have hvcell : ∀ z ∈ euclideanCylinderCell d T, v (cellMap z) = V z := fun z hz => by
    simp only [v]
    rw [joinPoint_cylinderSection_cellMap hz]
  have hvint : Integrable v (cylinderMeasure d T) := by
    refine ((cellMap_measurePreserving d T).integrable_comp hvm.aestronglyMeasurable).mp ?_
    refine hVI.congr ?_
    exact (ae_restrict_of_forall_mem hmeasΩ fun z hz => (hvcell z hz).symm)
  refine ⟨φ, v, hφ, hvm, hvint, ?_⟩
  have hconv' : Tendsto (fun n => eLpNorm (cellLift (u (φ n)) - V) 1
      (volume.restrict (euclideanCylinderCell d T))) atTop (𝓝 0) := by
    refine hconv.congr fun n => ?_
    exact eLpNorm_congr_ae ((ae_eq_refl _).sub hVae)
  have hvals : ∀ n, ∫ z, |u (φ n) z - v z| ∂cylinderMeasure d T =
      (eLpNorm (cellLift (u (φ n)) - V) 1
        (volume.restrict (euclideanCylinderCell d T))).toReal := fun n => by
    have hm : AEStronglyMeasurable (fun w => ‖u (φ n) w - v w‖) (cylinderMeasure d T) :=
      ((hBV (φ n)).2.1.aestronglyMeasurable.sub hvm.aestronglyMeasurable).norm
    have h1 : ∫ z, |u (φ n) z - v z| ∂cylinderMeasure d T =
        ∫ z in euclideanCylinderCell d T, ‖(cellLift (u (φ n)) - V) z‖ := by
      simp only [← Real.norm_eq_abs]
      rw [← integral_cell_comp T hm]
      refine setIntegral_congr_fun hmeasΩ fun z hz => ?_
      simp only [Pi.sub_apply, cellLift_eq, Function.comp, hvcell z hz]
    have hU : AEStronglyMeasurable (cellLift (u (φ n)) - V)
        (volume.restrict (euclideanCylinderCell d T)) :=
      ((hcell (φ n)).1.1.aestronglyMeasurable).sub hVm.aestronglyMeasurable
    rw [h1, integral_norm_eq_lintegral_enorm hU, eLpNorm_one_eq_lintegral_enorm hU]
  simp only [hvals]
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv'
  simpa only [Function.comp_def, ENNReal.toReal_zero] using this

end

end AnalysisBase.BoundedVariation
