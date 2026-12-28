/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Deformation
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Spec.Domains.OutwardNormal
import AnalysisBase.Spec.Sobolev.LipschitzTrace
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.PlaneBridge

/-!
# The plane `ℝ × ℝ` and the Euclidean plane of the library, for Proposition 5.8

The challenge works with functions on `ℝ × ℝ`, while the library's bounded deformation and
Lipschitz domains live on `EuclideanSpace ℝ (Fin 2)`. This file builds on `PlaneBridge.lean`,
which transports the objects along `toPlane` (namespace `CrowdCollision.Coerc`), and adds what the
smooth optimality argument needs on top of it: test functions and coordinate derivatives composed
with `toPlane` without a sign, and the lift of a function of `ℝ × ℝ` to the Euclidean plane.
-/

noncomputable section

namespace CrowdCollision

namespace SmoothOpt

open MeasureTheory Set Filter Topology Coerc
open scoped ENNReal NNReal ContDiff

/-! ### Test functions and derivatives without a sign -/

theorem toPlaneCE_symm_apply (y : Plane) : toPlaneCE.symm y = ofPlane y := rfl

theorem isTestFn_comp' {Ω : Set (ℝ × ℝ)} {Φ : Plane → ℝ} (h1 : ContDiff ℝ ∞ Φ)
    (h2 : HasCompactSupport Φ) (h3 : tsupport Φ ⊆ toPlane '' Ω) :
    IsTestFn Ω (fun p => Φ (toPlane p)) := by
  refine ⟨h1.comp contDiff_toPlane, ?_, ?_⟩
  · exact h2.comp_isClosedEmbedding toPlaneCE.toHomeomorph.isClosedEmbedding
  · rw [tsupport_comp_toPlane]
    intro p hp
    obtain ⟨q, hq, hqp⟩ := h3 hp
    rwa [← toPlane_injective hqp]

theorem fderiv_comp_toPlane' {Φ : Plane → ℝ} (hΦ : Differentiable ℝ Φ) (p v : ℝ × ℝ) :
    fderiv ℝ (fun q => Φ (toPlane q)) p v = fderiv ℝ Φ (toPlane p) (toPlane v) := by
  have h : HasFDerivAt (fun q => Φ (toPlane q))
      ((fderiv ℝ Φ (toPlane p)).comp (toPlaneCE : (ℝ × ℝ) →L[ℝ] Plane)) p :=
    (hΦ (toPlane p)).hasFDerivAt.comp p toPlaneCE.hasFDerivAt
  rw [h.fderiv]
  rfl

theorem dx_comp {Φ : Plane → ℝ} (hΦ : Differentiable ℝ Φ) (p : ℝ × ℝ) :
    dx (fun q => Φ (toPlane q)) p = AnalysisBase.BoundedVariation.coordDeriv Φ 0 (toPlane p) := by
  unfold dx AnalysisBase.BoundedVariation.coordDeriv
  rw [fderiv_comp_toPlane' hΦ, toPlane_one_zero]

theorem dy_comp {Φ : Plane → ℝ} (hΦ : Differentiable ℝ Φ) (p : ℝ × ℝ) :
    dy (fun q => Φ (toPlane q)) p = AnalysisBase.BoundedVariation.coordDeriv Φ 1 (toPlane p) := by
  unfold dy AnalysisBase.BoundedVariation.coordDeriv
  rw [fderiv_comp_toPlane' hΦ, toPlane_zero_one]

/-- A function of `ℝ × ℝ` as a function of the Euclidean plane. -/
def liftFn (Y : ℝ × ℝ → ℝ) (y : Plane) : ℝ := Y (ofPlane y)

@[simp] theorem liftFn_toPlane (Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : liftFn Y (toPlane p) = Y p := by
  simp [liftFn]

theorem liftFn_comp (Y : ℝ × ℝ → ℝ) : (fun q => liftFn Y (toPlane q)) = Y := by
  funext q; simp

theorem liftFn_eq (Y : ℝ × ℝ → ℝ) : liftFn Y = Y ∘ toPlaneCE.symm := by
  funext y; simp [liftFn, toPlaneCE_symm_apply]

theorem contDiff_liftFn {n : WithTop ℕ∞} {Y : ℝ × ℝ → ℝ} (hY : ContDiff ℝ n Y) :
    ContDiff ℝ n (liftFn Y) := by
  rw [liftFn_eq]; exact hY.comp toPlaneCE.symm.contDiff

theorem hasCompactSupport_liftFn {Y : ℝ × ℝ → ℝ} (hY : HasCompactSupport Y) :
    HasCompactSupport (liftFn Y) := by
  rw [liftFn_eq]
  exact hY.comp_isClosedEmbedding toPlaneCE.symm.toHomeomorph.isClosedEmbedding

theorem differentiable_liftFn {Y : ℝ × ℝ → ℝ} (hY : Differentiable ℝ Y) :
    Differentiable ℝ (liftFn Y) := by
  rw [liftFn_eq]; exact hY.comp toPlaneCE.symm.differentiable

theorem coordDeriv_liftFn_zero {Y : ℝ × ℝ → ℝ} (hY : Differentiable ℝ Y) (p : ℝ × ℝ) :
    AnalysisBase.BoundedVariation.coordDeriv (liftFn Y) 0 (toPlane p) = dx Y p := by
  have := dx_comp (differentiable_liftFn hY) p
  rw [liftFn_comp] at this
  exact this.symm

theorem coordDeriv_liftFn_one {Y : ℝ × ℝ → ℝ} (hY : Differentiable ℝ Y) (p : ℝ × ℝ) :
    AnalysisBase.BoundedVariation.coordDeriv (liftFn Y) 1 (toPlane p) = dy Y p := by
  have := dy_comp (differentiable_liftFn hY) p
  rw [liftFn_comp] at this
  exact this.symm

end SmoothOpt

end CrowdCollision
