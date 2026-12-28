/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Deformation

/-!
# Challenge: elementary properties of bounded deformation

Almost-everywhere invariance and lower semicontinuity of the total deformation, the inclusions
`W^{1,1} ⊆ BD` and `BV ⊆ BD` with their bounds, and the vanishing deformation of rigid
displacements (Temam, *Mathematical Problems in Plasticity*, Chapter II, §1).
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- The total deformation depends only on the almost-everywhere class of `u` on `Ω`. -/
theorem deformationVariation_congr_ae {Ω : Set (E d)} {u v : E d → E d}
    (h : u =ᵐ[volume.restrict Ω] v) : deformationVariation Ω u = deformationVariation Ω v := by
  sorry

/-- **Lower semicontinuity of the total deformation** under `L¹(Ω)` convergence. -/
theorem deformationVariation_lowerSemicontinuous {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : ℕ → E d → E d} {v : E d → E d}
    (hu : ∀ n, Integrable (u n) (volume.restrict Ω)) (hv : Integrable v (volume.restrict Ω))
    (hconv : Tendsto (fun n => eLpNorm (u n - v) 1 (volume.restrict Ω)) atTop (𝓝 0)) :
    deformationVariation Ω v ≤ Filter.liminf (fun n => deformationVariation Ω (u n)) atTop := by
  sorry

/-- **Sobolev fields have bounded deformation.** If `G i j` is an integrable weak derivative
`∂ⱼuᵢ` on `Ω`, then `|ε(u)|(Ω) ≤ ∫_Ω |(G + Gᵀ)/2|`, with the Frobenius norm. -/
theorem deformationVariation_le_lintegral_sym {Ω : Set (E d)} {u : E d → E d}
    {G : Fin d → Fin d → E d → ℝ} (hu : Integrable u (volume.restrict Ω))
    (hG : ∀ i j, Integrable (G i j) (volume.restrict Ω))
    (hweak : ∀ φ : SmoothTest d Ω, ∀ i j,
      (∫ x in Ω, u x i * coordDeriv φ.val j x) = -∫ x in Ω, G i j x * φ.val x) :
    deformationVariation Ω u ≤
      ∫⁻ x in Ω, ENNReal.ofReal (√(∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2)) := by
  sorry

/-- **`W^{1,1}(Ω; ℝ^d) ⊆ BD(Ω)`**, with `|ε(u)|(Ω) ≤ ∫_Ω |∇u|` (Frobenius norm). -/
theorem deformationVariation_le_lintegral_grad {Ω : Set (E d)} {u : E d → E d}
    {G : Fin d → Fin d → E d → ℝ} (hu : Integrable u (volume.restrict Ω))
    (hG : ∀ i j, Integrable (G i j) (volume.restrict Ω))
    (hweak : ∀ φ : SmoothTest d Ω, ∀ i j,
      (∫ x in Ω, u x i * coordDeriv φ.val j x) = -∫ x in Ω, G i j x * φ.val x) :
    deformationVariation Ω u ≤ ∫⁻ x in Ω, ENNReal.ofReal (√(∑ i, ∑ j, G i j x ^ 2)) := by
  sorry

/-- `W^{1,1}(Ω; ℝ^d) ⊆ BD(Ω)`: a field with integrable weak gradient has bounded deformation. -/
theorem memBD_of_weakGradient {Ω : Set (E d)} {u : E d → E d}
    {G : Fin d → Fin d → E d → ℝ} (hu : Integrable u (volume.restrict Ω))
    (hG : ∀ i j, Integrable (G i j) (volume.restrict Ω))
    (hweak : ∀ φ : SmoothTest d Ω, ∀ i j,
      (∫ x in Ω, u x i * coordDeriv φ.val j x) = -∫ x in Ω, G i j x * φ.val x) :
    MemBD Ω u := by
  sorry

/-- **`BV ⊆ BD`.** The total deformation is at most the sum of the variations of the
components. -/
theorem deformationVariation_le_sum_variation {Ω : Set (E d)} {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) :
    deformationVariation Ω u ≤ ∑ i, variation Ω (fun x => u x i) := by
  sorry

/-- A field whose components are BV has bounded deformation. -/
theorem memBD_of_memBV {Ω : Set (E d)} {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (hbv : ∀ i, MemBV Ω (fun x => u x i)) :
    MemBD Ω u := by
  sorry

/-- **Rigid displacements have zero deformation** on every open set. -/
theorem deformationVariation_rigid {Ω : Set (E d)} {r : E d → E d} (hr : IsRigidMotion r) :
    deformationVariation Ω r = 0 := by
  sorry

end AnalysisBase.BoundedVariation
