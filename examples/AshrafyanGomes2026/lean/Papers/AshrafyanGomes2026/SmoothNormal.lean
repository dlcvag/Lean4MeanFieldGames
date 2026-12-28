/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.OuterNormal
import AnalysisBase.Domains.LipschitzGaussGreen
import Papers.AshrafyanGomes2026.SmoothPlane

/-!
# The outward normal of the challenge is the library's outer unit normal

The challenge states the outward normal `ν` of `Ω ⊆ ℝ × ℝ` through graph charts `(e, φ)` of the
Euclidean plane (`IsOutwardNormal`) and arclength as `μH[1]`. The library states it as an outer
unit normal for the surface measure `boundaryMeasure` (`IsOuterUnitNormal`), the form the trace
theorem of bounded deformation uses.

* `boundaryMeasure_eq`: in the plane the surface measure is arclength on the frontier;
* `chartNormal_eq`: a library chart `c` and the challenge chart `(e, φ)` it gives have the same
  normal;
* `isOutwardNormal_toPlane`: the challenge's `IsOutwardNormal Ω ν` gives the library's for
  `toPlane '' Ω`;
* `isOuterUnitNormal_of_isOutwardNormal`: an outward normal is an outer unit normal, as in the
  proof of `AnalysisBase.Domains.exists_isOuterUnitNormal_of_lipschitz`, which it copies.
-/

noncomputable section

namespace CrowdCollision

namespace SmoothOpt

open MeasureTheory Set Metric AnalysisBase.Domains AnalysisBase.Sobolev Coerc
open scoped ENNReal NNReal Gradient RealInnerProductSpace

/-- The point of `ℝ¹` with coordinate `t`. -/
def pt1 (t : ℝ) : Ambient 1 := WithLp.toLp 2 (fun _ : Fin 1 => t)

@[simp] theorem pt1_apply (t : ℝ) (i : Fin 1) : pt1 t i = t := rfl

theorem pt1_coord (z : Ambient 1) : pt1 (z 0) = z := by
  ext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

theorem pt1_eq_smul (t : ℝ) : pt1 t = t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp

theorem lipschitz_pt1 : LipschitzWith 1 pt1 :=
  LipschitzWith.of_dist_le_mul fun a b => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, EuclideanSpace.dist_eq]
    simp [pt1, Real.dist_eq, Real.sqrt_sq_eq_abs]

theorem norm_pt1 (t : ℝ) : ‖pt1 t‖ = |t| := by
  rw [EuclideanSpace.norm_eq]
  simp [pt1, Real.sqrt_sq_eq_abs]

theorem differentiable_pt1 : Differentiable ℝ pt1 := by
  have : pt1 = fun t : ℝ => t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := funext pt1_eq_smul
  rw [this]
  fun_prop

/-- The gradient of a function of the line `ℝ¹` is the point with coordinate its derivative. -/
theorem gradient_pt1 (γ : Ambient 1 → ℝ) (z : Ambient 1) :
    ∇ γ z = pt1 (deriv (fun t => γ (pt1 t)) (z 0)) := by
  set φ : ℝ → ℝ := fun t => γ (pt1 t) with hφ
  have hγ : γ = fun x => φ (x 0) := by
    funext x
    simp [hφ, pt1_coord]
  by_cases hd : DifferentiableAt ℝ φ (z 0)
  · have hproj : HasFDerivAt (fun x : Ambient 1 => x 0)
        (EuclideanSpace.proj (0 : Fin 1) : Ambient 1 →L[ℝ] ℝ) z :=
      (EuclideanSpace.proj (0 : Fin 1) : Ambient 1 →L[ℝ] ℝ).hasFDerivAt
    have h1 : HasFDerivAt γ
        ((deriv φ (z 0)) • (EuclideanSpace.proj (0 : Fin 1) : Ambient 1 →L[ℝ] ℝ)) z := by
      rw [hγ]
      exact hd.hasDerivAt.comp_hasFDerivAt z hproj
    have h2 : InnerProductSpace.toDual ℝ (Ambient 1) (pt1 (deriv φ (z 0))) =
        (deriv φ (z 0)) • (EuclideanSpace.proj (0 : Fin 1) : Ambient 1 →L[ℝ] ℝ) := by
      ext x
      simp [InnerProductSpace.toDual_apply_apply, pt1, PiLp.inner_apply, mul_comm]
    rw [← h2] at h1
    exact (hasGradientAt_iff_hasFDerivAt.2 h1).gradient
  · have hγd : ¬ DifferentiableAt ℝ γ z := by
      intro hγd
      apply hd
      have hγd' : DifferentiableAt ℝ γ (pt1 (z 0)) := by rw [pt1_coord]; exact hγd
      exact hγd'.comp (z 0) (differentiable_pt1 (z 0))
    have h0 : pt1 0 = 0 := by ext i; simp [pt1]
    rw [deriv_zero_of_not_differentiableAt hd, h0]
    simp [gradient, fderiv_zero_of_not_differentiableAt hγd]

/-- The challenge's chart normal of the chart `(e, φ)` of a library chart `c` is `c`'s normal. -/
theorem chartNormal_eq (c : LipschitzChart 1) (y : Plane) :
    chartNormal (c.motion.trans chartIso.symm.toAffineIsometryEquiv)
      (fun t => c.graph (pt1 t)) y = c.outwardNormal y := by
  unfold chartNormal LipschitzChart.outwardNormal graphNormal
  set z := (c.motion y).snd with hz
  have h1 : ((c.motion.trans chartIso.symm.toAffineIsometryEquiv) y) 1 = z 0 := rfl
  rw [h1, gradient_pt1, norm_pt1, sq_abs]
  set d := deriv (fun t => c.graph (pt1 t)) (z 0)
  have hlin : ∀ v : Plane,
      (c.motion.trans chartIso.symm.toAffineIsometryEquiv).linearIsometryEquiv.symm v =
      c.motion.linearIsometryEquiv.symm (chartIso v) := fun v => rfl
  rw [hlin]
  congr 1

/-- In the plane the surface measure is arclength on the frontier. -/
theorem boundaryMeasure_eq (Ω' : Set Plane) :
    boundaryMeasure (n := 1) Ω' = arclength.restrict (frontier Ω') := by
  have hvol : volume (Metric.ball (0 : Ambient 1) 1) = 2 := by
    rw [InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp) 0 1]
    simp
  unfold boundaryMeasure surfaceHausdorff arclength
  have h2 : (2 : ℝ≥0∞) / 2 ^ 1 = 1 := by
    rw [pow_one]; exact ENNReal.div_self (by norm_num) (by norm_num)
  rw [hvol, h2, one_smul]
  simp

theorem lipschitz_graph_pt1 (c : LipschitzChart 1) :
    LipschitzWith (c.lip * 1) (fun t : ℝ => c.graph (pt1 t)) :=
  c.lipschitz.comp lipschitz_pt1

/-- The challenge's outward normal is the library's outward normal of the transported domain. -/
theorem isOutwardNormal_toPlane {Ω : Set (ℝ × ℝ)} {ν : Plane → Plane}
    (hν : CrowdCollision.IsOutwardNormal Ω ν) :
    AnalysisBase.Domains.IsOutwardNormal (n := 1) (toPlane '' Ω) ν := by
  refine ⟨hν.1, fun c x₀ hfit => ?_⟩
  have hset : (c.motion.trans chartIso.symm.toAffineIsometryEquiv) ''
        (toPlane '' Ω ∩ Metric.ball (toPlane (ofPlane x₀)) c.radius) =
      {y : Plane | (fun t => c.graph (pt1 t)) (y 1) < y 0} ∩
        (c.motion.trans chartIso.symm.toAffineIsometryEquiv) ''
          Metric.ball (toPlane (ofPlane x₀)) c.radius := by
    rw [toPlane_ofPlane]
    have hc : ∀ S : Set Plane,
        (c.motion.trans chartIso.symm.toAffineIsometryEquiv) '' S =
          chartIso.symm '' (c.motion '' S) := fun S => by
      rw [Set.image_image]
      rfl
    have hfit' : c.motion '' (toPlane '' Ω ∩ Metric.ball x₀ c.radius) =
        graphRegion c.graph ∩ c.motion '' Metric.ball x₀ c.radius := hfit
    rw [hc, hc, hfit', Set.image_inter chartIso.symm.injective]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : c.graph x.snd < x.fst := hx
      have : x.snd = pt1 (x.snd 0) := (pt1_coord x.snd).symm
      show c.graph (pt1 ((chartIso.symm x) 1)) < (chartIso.symm x) 0
      simpa [chartIso_symm_apply, ← this] using hx'
    · intro hy
      refine ⟨chartIso y, ?_, chartIso.symm_apply_apply y⟩
      exact hy
  have hae := hν.2 (c.motion.trans chartIso.symm.toAffineIsometryEquiv)
    (fun t => c.graph (pt1 t)) _ c.radius (ofPlane x₀) (lipschitz_graph_pt1 c) c.radius_pos hset
  rw [boundaryMeasure_eq]
  filter_upwards [hae] with y hy hyb
  rw [hy (by rwa [toPlane_ofPlane]), chartNormal_eq]

/-- **An outward unit normal is an outer unit normal.** The proof is the one of
`AnalysisBase.Domains.exists_isOuterUnitNormal_of_lipschitz`, for any outward normal `ν`. -/
theorem isOuterUnitNormal_of_isOutwardNormal {n : ℕ} {Ω : Set (Ambient (n + 1))}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hL : AnalysisBase.Domains.HasLipschitzBoundary Ω)
    {ν : Ambient (n + 1) → Ambient (n + 1)} (hν : AnalysisBase.Domains.IsOutwardNormal Ω ν) :
    IsOuterUnitNormal Ω ν := by
  refine ⟨hν.1, ?_, fun φ hφ _ => ?_⟩
  · exact AnalysisBase.Domains.IsOutwardNormal.ae_norm_eq_one
      (Ω := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens _)) hb hL hν
  · have hc : ∀ i, ContDiff ℝ 1 (fun y => φ y i) := fun i =>
      (EuclideanSpace.proj i : Ambient (n + 1) →L[ℝ] ℝ).contDiff.comp hφ
    have key := fun i => integral_fderiv_eq_integral_boundaryMeasure
      (Ω := (⟨Ω, hΩ⟩ : TopologicalSpace.Opens (Ambient (n + 1)))) hb hL hν (hc i) i
    simp only [TopologicalSpace.Opens.coe_mk] at key
    have e : ∀ x, ⟪φ x, ν x⟫ = ∑ i, φ x i * ν x i := fun x => by
      simp [PiLp.inner_apply, mul_comm]
    simp only [e]
    refine ⟨integrable_finsetSum _ fun i _ => (key i).2.1, ?_⟩
    unfold euclidDiv
    rw [integral_finsetSum _ fun i _ => (key i).1, integral_finsetSum _ fun i _ => (key i).2.1]
    exact Finset.sum_congr rfl fun i _ => (key i).2.2

end SmoothOpt

end CrowdCollision
