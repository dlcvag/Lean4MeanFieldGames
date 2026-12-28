/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Deformation
import AnalysisBase.BoundedVariation.DeformationTensor

/-!
# Smooth fields with zero symmetric gradient on a ball are rigid

The classical step of the kernel of the symmetric gradient: a smooth field `v` on `E d` with
`∂ⱼvᵢ + ∂ᵢvⱼ = 0` on a ball is a rigid displacement there.

* `bdKer_coordDeriv_eq_zero_of_all`: a smooth function with zero coordinate derivatives on an
  open set has zero Fréchet derivative there.
* `bdKer_secondDeriv_eq_zero`: the second derivatives of such a field vanish, since the tensor
  `∂ₖ∂ⱼvᵢ` is symmetric in `(k, j)` and antisymmetric in `(j, i)`.
* `bdKer_rigid_of_symGrad_zero`: the conclusion on the ball.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- A continuous linear functional vanishing on the coordinate vectors vanishes. -/
theorem bdKer_clm_eq_zero {L : E d →L[ℝ] ℝ} (h : ∀ c, L (EuclideanSpace.single c 1) = 0) :
    L = 0 := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext
  intro c
  simpa using h c

/-- A function whose coordinate derivatives vanish at `x` has zero derivative there. -/
theorem bdKer_fderiv_eq_zero {f : E d → ℝ} {x : E d} (h : ∀ c, coordDeriv f c x = 0) :
    fderiv ℝ f x = 0 :=
  bdKer_clm_eq_zero h

/-- The second derivatives of a smooth field with zero symmetric gradient on an open set
vanish there. -/
theorem bdKer_secondDeriv_eq_zero {U : Set (E d)} (hU : IsOpen U) {v : E d → E d}
    (hv : ∀ a, ContDiff ℝ ∞ (fun x => v x a))
    (hε : ∀ a b, ∀ x ∈ U,
      coordDeriv (fun y => v y a) b x + coordDeriv (fun y => v y b) a x = 0)
    {x : E d} (hx : x ∈ U) (a b c : Fin d) :
    coordDeriv (coordDeriv (fun y => v y a) b) c x = 0 := by
  set g : Fin d → Fin d → E d → ℝ := fun a b => coordDeriv (fun y => v y a) b with hg
  have hgs : ∀ a b, ContDiff ℝ ∞ (g a b) := fun a b => contDiff_coordDeriv (hv a) b
  have sym : ∀ a b c, coordDeriv (g a b) c x = coordDeriv (g a c) b x := fun a b c =>
    coordDeriv_coordDeriv_comm (hv a) b c x
  have anti : ∀ a b c, coordDeriv (g a b) c x = - coordDeriv (g b a) c x := by
    intro a b c
    have hev : (fun y => g a b y + g b a y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hε a b y hy
    have h1 : coordDeriv (fun y => g a b y + g b a y) c x = 0 := by
      unfold coordDeriv
      rw [hev.fderiv_eq]; simp
    rw [coordDeriv_add ((hgs a b).differentiable (by simp) x)
      ((hgs b a).differentiable (by simp) x)] at h1
    linarith
  change coordDeriv (g a b) c x = 0
  have e1 := sym a b c
  have e2 := anti a c b
  have e3 := sym c a b
  have e4 := anti c b a
  have e5 := sym b c a
  have e6 := anti b a c
  linarith

/-- **A smooth field with zero symmetric gradient on a ball is rigid there.** -/
theorem bdKer_rigid_of_symGrad_zero {x₀ : E d} {r : ℝ} (hr : 0 < r) {v : E d → E d}
    (hv : ∀ a, ContDiff ℝ ∞ (fun x => v x a))
    (hε : ∀ a b, ∀ x ∈ Metric.ball x₀ r,
      coordDeriv (fun y => v y a) b x + coordDeriv (fun y => v y b) a x = 0) :
    ∃ (c : E d) (B : E d →L[ℝ] E d), (∀ x y, ⟪B x, y⟫ = -⟪x, B y⟫) ∧
      ∀ x ∈ Metric.ball x₀ r, v x = c + B x := by
  set U := Metric.ball x₀ r with hUdef
  have hU : IsOpen U := Metric.isOpen_ball
  have hx₀ : x₀ ∈ U := Metric.mem_ball_self hr
  have hpc : IsPreconnected U := (convex_ball x₀ r).isPreconnected
  set g : Fin d → Fin d → E d → ℝ := fun a b => coordDeriv (fun y => v y a) b with hg
  have hgs : ∀ a b, ContDiff ℝ ∞ (g a b) := fun a b => contDiff_coordDeriv (hv a) b
  have hgc : ∀ a b, ∀ x ∈ U, ∀ y ∈ U, g a b x = g a b y := by
    intro a b x hx y hy
    refine hU.is_const_of_fderiv_eq_zero hpc
      ((hgs a b).differentiable (by simp)).differentiableOn (fun z hz => ?_) hx hy
    exact bdKer_fderiv_eq_zero fun c => bdKer_secondDeriv_eq_zero hU hv hε hz a b c
  set C : Matrix (Fin d) (Fin d) ℝ := fun a b => g a b x₀ with hC
  have hCskew : ∀ a b, C a b = - C b a := by
    intro a b
    have := hε a b x₀ hx₀
    simp only [hC, hg]
    linarith
  set B : E d →L[ℝ] E d := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin C) with hB
  have hBapp : ∀ x a, B x a = ∑ b, C a b * x b := by
    intro x a
    simp [hB, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  set F : Fin d → E d → ℝ := fun a y => v y a - B y a with hF
  have hFd : ∀ a, ContDiff ℝ ∞ (F a) := by
    intro a
    have : ContDiff ℝ ∞ (fun y => B y a) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) a).comp B).contDiff
    exact (hv a).sub this
  have hFc : ∀ a, ∀ x ∈ U, F a x = F a x₀ := by
    intro a x hx
    refine hU.is_const_of_fderiv_eq_zero hpc
      ((hFd a).differentiable (by simp)).differentiableOn (fun z hz => ?_) hx hx₀
    refine bdKer_fderiv_eq_zero fun c => ?_
    have h1 : coordDeriv (F a) c z = g a c z - C a c := by
      have hBd : DifferentiableAt ℝ (fun y => B y a) z :=
        (((EuclideanSpace.proj (𝕜 := ℝ) a).comp B).differentiable) z
      simp only [hF]
      rw [coordDeriv_sub ((hv a).differentiable (by simp) z) hBd]
      have : coordDeriv (fun y => B y a) c z = C a c := by
        simp only [coordDeriv]
        have : fderiv ℝ (fun y => B y a) z = (EuclideanSpace.proj (𝕜 := ℝ) a).comp B :=
          ((EuclideanSpace.proj (𝕜 := ℝ) a).comp B).fderiv
        rw [this]
        simp [hBapp, PiLp.single_apply]
      rw [this]
    rw [h1, hgc a c z hz x₀ hx₀]
    simp [hC]
  refine ⟨WithLp.toLp 2 fun a => F a x₀, B, ?_, ?_⟩
  · intro x y
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hBapp]
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hCskew b a]; ring
  · intro x hx
    ext a
    have := hFc a x hx
    simp only [hF] at this
    simp
    linarith

end AnalysisBase.BoundedVariation
