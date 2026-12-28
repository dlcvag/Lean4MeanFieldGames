/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.BoxMeasure
import AnalysisBase.Domains.BoxIntegrationByParts

/-!
# Divergence theorem and Green identities on a box, with the face and surface measures

`BoxIntegrationByParts` proves the Gauss–Green theorem and the integration by parts formula on
the closed box `Set.Icc a b ⊆ Fin (n + 1) → ℝ` with the face terms written as integrals over
`Icc (a ∘ i.succAbove) (b ∘ i.succAbove)` of the function composed with `Fin.insertNth`. This
module restates them, without reproving the calculus, with the bulk measure `boxMeasure a b`, the
face measures `faceMeasure a b i c` and the surface measure `surfaceMeasure a b` of
`BoxMeasure`, and with the outward normal `boxNormal`. All functions are `C¹` near the closed box
(`ContDiffAt ℝ 1` at every point of `Icc a b`, the form of the existing files), so they need not
vanish anywhere on the boundary.

* `box_gauss_green_faceMeasure`: `∫_Ω div F = Σᵢ (∫_{xᵢ = bᵢ} Fᵢ - ∫_{xᵢ = aᵢ} Fᵢ)`.
* `box_divergence_theorem`: `∫_Ω div F = ∫_{∂Ω} F · ν dσ`.
* `box_integration_by_parts_faceMeasure` and `box_integration_by_parts_surface`:
  `∫_Ω u ∂ᵢv + ∫_Ω v ∂ᵢu` as face terms, and as `∫_{∂Ω} u v νᵢ dσ`.
* `box_green_vector_identity`: `∫_Ω φ div w + ∫_Ω w · ∇φ = ∫_{∂Ω} φ w · ν dσ`.

The Laplacian forms (`box_green_first_identity` etc. of `BoxGreen`) are not repeated.
-/

open MeasureTheory Set Filter

namespace AnalysisBase.Domains

noncomputable section

variable {n : ℕ} {a b : Fin (n + 1) → ℝ}

private theorem continuousOn_comp_of_contDiffAt {F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (hF : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 F x) (k : Fin (n + 1)) :
    ContinuousOn (fun x => F x k) (Icc a b) := fun x hx =>
  ((continuous_apply k).continuousAt.comp (hF x hx).continuousAt).continuousWithinAt

private theorem continuousOn_of_contDiffAt {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) : ContinuousOn u (Icc a b) := fun x hx =>
  (hu x hx).continuousAt.continuousWithinAt

private theorem continuousOn_partial {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (i : Fin (n + 1)) :
    ContinuousOn (fun x => fderiv ℝ u x (Pi.single i 1)) (Icc a b) := fun x hx =>
  (((hu x hx).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).continuousWithinAt

/-- **Gauss–Green on a box, with face measures.** For `F` of class `C¹` near the closed box,
the integral of the divergence over the open box is the sum over the coordinates `i` of the
integral of `Fᵢ` over the face `{xᵢ = bᵢ}` minus its integral over the face `{xᵢ = aᵢ}`.
This is `box_gauss_green` with `integral_faceMeasure` and `integral_boxMeasure_eq_Icc`. -/
theorem box_gauss_green_faceMeasure (hle : a ≤ b)
    {F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} (hF : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 F x) :
    ∫ x, ∑ i, fderiv ℝ F x (Pi.single i 1) i ∂boxMeasure a b =
      ∑ i, ((∫ x, F x i ∂faceMeasure a b i (b i)) - ∫ x, F x i ∂faceMeasure a b i (a i)) := by
  rw [integral_boxMeasure_eq_Icc, box_gauss_green hle hF]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_faceMeasure, integral_faceMeasure]

/-- **The divergence theorem on a box.** `∫_Ω div F dx = ∫_{∂Ω} F · ν dσ`, with `σ` the surface
measure and `ν` the outward normal; the box is nondegenerate (`aᵢ < bᵢ`). -/
theorem box_divergence_theorem (hab : ∀ i, a i < b i)
    {F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} (hF : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 F x) :
    ∫ x, ∑ i, fderiv ℝ F x (Pi.single i 1) i ∂boxMeasure a b =
      ∫ x, ∑ k, F x k * boxNormal a b x k ∂surfaceMeasure a b := by
  rw [box_gauss_green_faceMeasure (fun i => (hab i).le) hF,
    integral_surfaceMeasure_normal a b hab (continuousOn_comp_of_contDiffAt hF)]

/-- **Integration by parts on a box, with face measures.** For `u`, `v` of class `C¹` near the
closed box, `∫_Ω u ∂ᵢv + ∫_Ω v ∂ᵢu = ∫_{xᵢ = bᵢ} u v - ∫_{xᵢ = aᵢ} u v`. -/
theorem box_integration_by_parts_faceMeasure (hle : a ≤ b)
    {u v : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x) (i : Fin (n + 1)) :
    (∫ x, u x * fderiv ℝ v x (Pi.single i 1) ∂boxMeasure a b) +
        (∫ x, v x * fderiv ℝ u x (Pi.single i 1) ∂boxMeasure a b) =
      (∫ x, u x * v x ∂faceMeasure a b i (b i)) - ∫ x, u x * v x ∂faceMeasure a b i (a i) := by
  have h := box_integration_by_parts hle hu hv i
  rw [integral_boxMeasure_eq_Icc, integral_boxMeasure_eq_Icc, integral_faceMeasure,
    integral_faceMeasure]
  linarith

/-- **Integration by parts on a box, with the surface measure.**
`∫_Ω u ∂ᵢv + ∫_Ω v ∂ᵢu = ∫_{∂Ω} u v νᵢ dσ`. -/
theorem box_integration_by_parts_surface (hab : ∀ i, a i < b i)
    {u v : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x) (i : Fin (n + 1)) :
    (∫ x, u x * fderiv ℝ v x (Pi.single i 1) ∂boxMeasure a b) +
        (∫ x, v x * fderiv ℝ u x (Pi.single i 1) ∂boxMeasure a b) =
      ∫ x, (u x * v x) * boxNormal a b x i ∂surfaceMeasure a b := by
  rw [box_integration_by_parts_faceMeasure (fun j => (hab j).le) hu hv i]
  have hcont : ∀ k, ContinuousOn (fun x => (if k = i then u x * v x else 0)) (Icc a b) := by
    intro k
    by_cases hk : k = i
    · simp only [hk, ↓reduceIte]
      exact (continuousOn_of_contDiffAt hu).mul (continuousOn_of_contDiffAt hv)
    · simp only [hk, ↓reduceIte]
      exact continuousOn_const
  have := integral_surfaceMeasure_normal a b hab
    (F := fun x k => if k = i then u x * v x else 0) hcont
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
  rw [this]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- **Green's identity for a vector field on a box.** For a scalar `φ` and a vector field `w`
of class `C¹` near the closed box,
`∫_Ω φ div w + ∫_Ω w · ∇φ = ∫_{∂Ω} φ (w · ν) dσ`. -/
theorem box_green_vector_identity (hab : ∀ i, a i < b i)
    {φ : (Fin (n + 1) → ℝ) → ℝ} {w : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (hφ : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 φ x)
    (hw : ∀ i, ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (fun y => w y i) x) :
    (∫ x, φ x * ∑ i, fderiv ℝ (fun y => w y i) x (Pi.single i 1) ∂boxMeasure a b) +
        (∫ x, ∑ i, w x i * fderiv ℝ φ x (Pi.single i 1) ∂boxMeasure a b) =
      ∫ x, φ x * ∑ k, w x k * boxNormal a b x k ∂surfaceMeasure a b := by
  have hle : a ≤ b := fun i => (hab i).le
  have hI1 : ∀ i, Integrable (fun x => φ x * fderiv ℝ (fun y => w y i) x (Pi.single i 1))
      (boxMeasure a b) := fun i =>
    integrable_boxMeasure_of_continuousOn a b
      ((continuousOn_of_contDiffAt hφ).mul (continuousOn_partial (hw i) i))
  have hI2 : ∀ i, Integrable (fun x => w x i * fderiv ℝ φ x (Pi.single i 1))
      (boxMeasure a b) := fun i =>
    integrable_boxMeasure_of_continuousOn a b
      ((continuousOn_of_contDiffAt (hw i)).mul (continuousOn_partial hφ i))
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => hI1 i, integral_finsetSum _ fun i _ => hI2 i,
    ← Finset.sum_add_distrib]
  have hsurf := integral_surfaceMeasure_normal a b hab
    (F := fun x k => φ x * w x k) fun k =>
      (continuousOn_of_contDiffAt hφ).mul (continuousOn_of_contDiffAt (hw k))
  have hsurf' : ∫ x, ∑ k, φ x * (w x k * boxNormal a b x k) ∂surfaceMeasure a b =
      ∑ i, ((∫ x, φ x * w x i ∂faceMeasure a b i (b i)) -
        ∫ x, φ x * w x i ∂faceMeasure a b i (a i)) := by
    simpa [mul_assoc] using hsurf
  rw [hsurf']
  refine Finset.sum_congr rfl fun i _ => ?_
  have := box_integration_by_parts_faceMeasure hle hφ (hw i) i
  simpa [add_comm] using this

end

end AnalysisBase.Domains
