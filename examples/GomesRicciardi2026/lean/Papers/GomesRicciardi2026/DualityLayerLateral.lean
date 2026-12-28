/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityLayerEq
import AnalysisBase.Domains.BoxCylinder

/-!
# The lateral integral as a sum of face integrals (for the competitor)

Record: `docs/proposals/GR-DUALITY-3.md`. The challenge's `lateralMeasure`
(`dt ⊗ σ` with `σ` the sum of the `2N` face measures) is, definition by definition, the library's
`boxLateralMeasure`; for `g` continuous on `Q̄_T` and `N = n + 1`,
`∫ g d(lateralMeasure) = Σ_i (∫_0^T ∫_{x_i=a_i} g + ∫_0^T ∫_{x_i=b_i} g)`, with the face integrals
written as slice integrals over `Icc (a ∘ i.succAbove) (b ∘ i.succAbove)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Function Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

theorem lateralMeasure_eq_box {N : ℕ} (a b : Point N) (T : ℝ) :
    lateralMeasure a b T = AnalysisBase.Domains.boxLateralMeasure a b T := rfl

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ}

theorem closedCylinder_eq_Icc (a b : Point (n + 1)) (T : ℝ) :
    closedCylinder a b T = Icc 0 T ×ˢ Icc a b := by
  simp [closedCylinder, boxClosed, Set.pi_univ_Icc]

/-- A face integral, as a function of time, is integrable. -/
theorem integrable_face_time (hab : ∀ i, a i < b i) {g : SpaceTime (n + 1) → ℝ}
    (hg : ContinuousOn g (closedCylinder a b T)) (i : Fin (n + 1)) (upper : Bool) :
    Integrable (fun t => ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      g (t, i.insertNth (if upper then b i else a i) y)) (volume.restrict (Ioo 0 T)) := by
  have hle : a ≤ b := fun k => (hab k).le
  rw [closedCylinder_eq_Icc] at hg
  have h := (AnalysisBase.Domains.integrable_lateralFace_of_continuousOn a b T hle i upper
    hg).integral_prod_left
  refine h.congr (Eventually.of_forall fun t => ?_)
  exact AnalysisBase.Domains.integral_faceMeasure a b i _ (fun x => g (t, x))

theorem integral_lateral_eq (hab : ∀ i, a i < b i) {g : SpaceTime (n + 1) → ℝ}
    (hg : ContinuousOn g (closedCylinder a b T)) :
    ∫ z, g z ∂(lateralMeasure a b T) =
      ∑ i : Fin (n + 1), ((∫ t in Ioo 0 T, ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            g (t, i.insertNth (a i) y)) +
        ∫ t in Ioo 0 T, ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            g (t, i.insertNth (b i) y)) := by
  have hle : a ≤ b := fun k => (hab k).le
  have hg' := hg
  rw [closedCylinder_eq_Icc] at hg'
  have hI : ∀ (i : Fin (n + 1)) (upper : Bool),
      Integrable g (AnalysisBase.Domains.boxLateralFaceMeasure a b T i upper) := fun i upper =>
    AnalysisBase.Domains.integrable_lateralFace_of_continuousOn a b T hle i upper hg'
  have hface : ∀ (i : Fin (n + 1)) (upper : Bool),
      ∫ z, g z ∂(AnalysisBase.Domains.boxLateralFaceMeasure a b T i upper) =
        ∫ t in Ioo 0 T, ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          g (t, i.insertNth (if upper then b i else a i) y) := by
    intro i upper
    rw [AnalysisBase.Domains.integral_boxLateralFaceMeasure a b T hle i upper hg']
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    exact AnalysisBase.Domains.integral_faceMeasure a b i _ (fun x => g (t, x))
  rw [lateralMeasure_eq_box, AnalysisBase.Domains.boxLateralMeasure_eq_sum,
    integral_finsetSum_measure (fun i _ => (hI i false).add_measure (hI i true))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add_measure (hI i false) (hI i true), hface i false, hface i true]
  simp

end GomesRicciardiChallenge
end
