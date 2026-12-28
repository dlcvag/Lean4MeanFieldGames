/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.EuclideanLaplacian

/-!
# The Hopf–Cole transformation

Following D. A. Gomes, E. A. Pimentel, and V. Voskanyan, *Regularity Theory for Mean-Field Game
Systems* (2016), Section 5.5 (Theorem 5.14, printed p. 58), we prove on
`EuclideanSpace ℝ (Fin d)` the local differential identities and PDE equivalences for the
logarithmic Hopf–Cole transformation `-Real.log`:

* `PDEBase.HamiltonJacobi.laplacian_neg_log`: gradient and Laplacian of `y ↦ -Real.log (w y)` for
  positive `C^2` functions (Theorem 5.14 proof, printed p. 58);
* `PDEBase.HamiltonJacobi.hopf_cole_iff`: pointwise equivalence at `(x, t)` between the quadratic
  Hamilton–Jacobi equation for `-Real.log (w ·)` and the linear parabolic equation for `w`
  (Theorem 5.14, printed p. 58);
* `PDEBase.HamiltonJacobi.hopf_cole_fokker_planck_iff`: pointwise equivalence between the
  time-reversed backward quadratic Hamilton–Jacobi equation for `w(x, t) = -ln m(x, T - t)` and the
  forward Fokker–Planck equation (5.23) for `m > 0` (Theorem 5.14, printed p. 58).
-/

open Filter Topology Laplacian
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Spatial Hopf–Cole chain-rule identity** (Gomes–Pimentel–Voskanyan 2016, Theorem 5.14 proof,
Section 5.5, printed p. 58). If `w` is `C^2` at `x` with `0 < w x`, then `u(y) := -Real.log (w y)`
has gradient `-(w x)⁻¹ • gradient w x` at `x` and satisfies
`Δ u x = -Δ w x / w x + ‖gradient u x‖ ^ 2`. -/
theorem laplacian_neg_log {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hpos : 0 < w x) (hw : ContDiffAt ℝ 2 w x) :
    HasGradientAt (fun y => -Real.log (w y)) (-(w x)⁻¹ • gradient w x) x ∧
      Δ (fun y => -Real.log (w y)) x =
        -Δ w x / w x + ‖gradient (fun y => -Real.log (w y)) x‖ ^ 2 := by
  have hdw : DifferentiableAt ℝ w x := hw.differentiableAt two_ne_zero
  have hgrad : HasGradientAt (fun y => -Real.log (w y)) (-(w x)⁻¹ • gradient w x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_gradient, neg_smul]
    exact (hdw.hasFDerivAt.log hpos.ne').neg
  refine ⟨hgrad, ?_⟩
  have hw_pos_ev : ∀ᶠ y in 𝓝 x, 0 < w y :=
    hw.continuousAt.eventually (Ioi_mem_nhds hpos)
  have hev_fd :
      fderiv ℝ (fun z => -Real.log (w z)) =ᶠ[𝓝 x] fun y => (-(w y)⁻¹) • fderiv ℝ w y := by
    filter_upwards [hw.eventually (by simp), hw_pos_ev] with y hy hy_pos
    have hdy : DifferentiableAt ℝ w y := hy.differentiableAt two_ne_zero
    have hneg : HasFDerivAt (fun z => -Real.log (w z)) (-((w y)⁻¹ • fderiv ℝ w y)) y :=
      (hdy.hasFDerivAt.log hy_pos.ne').neg
    rw [hneg.fderiv, neg_smul]
  have hfd2_eq :
      fderiv ℝ (fderiv ℝ (fun z => -Real.log (w z))) x =
        fderiv ℝ (fun y => (-(w y)⁻¹) • fderiv ℝ w y) x :=
    Filter.EventuallyEq.fderiv_eq hev_fd
  have hc : HasFDerivAt (fun y => -(w y)⁻¹) (((w x ^ 2)⁻¹) • fderiv ℝ w x) x := by
    have hinv : HasFDerivAt (fun y => -(w y)⁻¹) (-((-(w x ^ 2)⁻¹) • fderiv ℝ w x)) x :=
      ((hasDerivAt_inv hpos.ne').comp_hasFDerivAt x hdw.hasFDerivAt).neg
    have heq :
        ((w x ^ 2)⁻¹) • fderiv ℝ w x = -((-(w x ^ 2)⁻¹) • fderiv ℝ w x) := by
      ext ξ
      simp only [neg_apply, smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact hinv
  have hdfw : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hprod :
      HasFDerivAt (fun y => (-(w y)⁻¹) • fderiv ℝ w y)
        ((-(w x)⁻¹) • fderiv ℝ (fderiv ℝ w) x +
          (((w x ^ 2)⁻¹) • fderiv ℝ w x).smulRight (fderiv ℝ w x)) x :=
    hc.smul hdfw.hasFDerivAt
  have hgrad_eq : gradient (fun y => -Real.log (w y)) x = -(w x)⁻¹ • gradient w x :=
    hgrad.gradient
  have hnorm_sq :
      ‖gradient (fun y => -Real.log (w y)) x‖ ^ 2 =
        ∑ i : Fin d, ((w x)⁻¹ * fderiv ℝ w x (EuclideanSpace.single i 1)) ^ 2 := by
    rw [hgrad_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_fderiv_single]
    ring
  have hne : w x ≠ 0 := hpos.ne'
  rw [laplacian_eq_sum_fderiv_euclidean, laplacian_eq_sum_fderiv_euclidean, hfd2_eq,
    hprod.fderiv, hnorm_sq,
    neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  field_simp [hne]

/-- **Pointwise Hopf–Cole equivalence** (Gomes–Pimentel–Voskanyan 2016, Theorem 5.14, Section 5.5,
printed p. 58). For `w` positive at `(x, t)`, spatially `C^2` at `x`, and with time derivative
`wt` at `t`, the transformed function `u = -Real.log ∘ w` has time derivative `-wt / w (x, t)` at
`t` and satisfies `ut + ‖∇_x u‖ ^ 2 + ⟪b, ∇_x u⟫ + c = Δ_x u` at `(x, t)` if and only if `w`
satisfies the linear equation `wt + ⟪b, ∇_x w⟫ - c * w (x, t) = Δ_x w` at `(x, t)`. -/
theorem hopf_cole_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {t wt : ℝ} {b : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hpos : 0 < w (x, t)) (hw_x : ContDiffAt ℝ 2 (fun y => w (y, t)) x)
    (hw_t : HasDerivAt (fun s => w (x, s)) wt t) :
    HasDerivAt (fun s => -Real.log (w (x, s))) (-wt / w (x, t)) t ∧
      ((-wt / w (x, t)) + ‖gradient (fun y => -Real.log (w (y, t))) x‖ ^ 2 +
          ⟪b, gradient (fun y => -Real.log (w (y, t))) x⟫ + c =
          Δ (fun y => -Real.log (w (y, t))) x ↔
        wt + ⟪b, gradient (fun y => w (y, t)) x⟫ - c * w (x, t) =
          Δ (fun y => w (y, t)) x) := by
  have hne : w (x, t) ≠ 0 := hpos.ne'
  have hut0 : HasDerivAt (fun s => -Real.log (w (x, s))) (-(wt / w (x, t))) t :=
    (hw_t.log hne).neg
  have hut : HasDerivAt (fun s => -Real.log (w (x, s))) (-wt / w (x, t)) t := by
    rw [neg_div]
    exact hut0
  obtain ⟨hgrad_u, hlap_u⟩ := laplacian_neg_log hpos hw_x
  have hgrad_eq :
      gradient (fun y => -Real.log (w (y, t))) x =
        -(w (x, t))⁻¹ • gradient (fun y => w (y, t)) x :=
    hgrad_u.gradient
  refine ⟨hut, ?_⟩
  rw [hlap_u, hgrad_eq, real_inner_smul_right]
  constructor <;> intro h
  · field_simp [hne] at h
    linarith
  · field_simp [hne]
    linarith

/-- **Time-reversed Hopf–Cole equivalence between Fokker–Planck and Hamilton–Jacobi**
(Gomes–Pimentel–Voskanyan 2016, Theorem 5.14, Section 5.5, printed p. 58). For `m > 0` at
`(x, T - t)` and `w(y, τ) := -Real.log (m (y, T - τ))`, `τ ↦ w(x, τ)` has derivative
`ms / m (x, T - t)` at `t`, and `w` satisfies the backward quadratic Hamilton–Jacobi equation
`-w_t + ‖∇_x w‖ ^ 2 + ⟪b, ∇_x w⟫ - div_x b = Δ_x w` at `(x, t)` if and only if `m` satisfies the
forward Fokker–Planck equation `m_s + div_x (m • b) = Δ_x m` at `(x, T - t)`. -/
theorem hopf_cole_fokker_planck_iff {d : ℕ} {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {T t ms : ℝ}
    {db : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hpos : 0 < m (x, T - t)) (hm_x : ContDiffAt ℝ 2 (fun y => m (y, T - t)) x)
    (hm_t : HasDerivAt (fun s => m (x, s)) ms (T - t))
    (hb_x : HasFDerivAt (fun y => b (y, T - t)) db x) :
    HasDerivAt (fun τ => -Real.log (m (x, T - τ))) (ms / m (x, T - t)) t ∧
      (-(ms / m (x, T - t)) +
          ‖gradient (fun y => -Real.log (m (y, T - t))) x‖ ^ 2 +
          ⟪b (x, T - t), gradient (fun y => -Real.log (m (y, T - t))) x⟫ -
          (∑ i : Fin d, ⟪db (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫) =
          Δ (fun y => -Real.log (m (y, T - t))) x ↔
        ms +
          (∑ i : Fin d,
            ⟪fderiv ℝ (fun y => m (y, T - t) • b (y, T - t)) x (EuclideanSpace.single i 1),
              EuclideanSpace.single i 1⟫) =
          Δ (fun y => m (y, T - t)) x) := by
  have hne : m (x, T - t) ≠ 0 := hpos.ne'
  have hsub0 : HasDerivAt (fun τ : ℝ => T - τ) (0 - 1) t :=
    (hasDerivAt_const t T).sub (hasDerivAt_id t)
  have hsub : HasDerivAt (fun τ : ℝ => T - τ) (-1) t := by
    have heq : (-1 : ℝ) = 0 - 1 := by ring
    rw [heq]
    exact hsub0
  have hm_comp0 : HasDerivAt (fun τ => m (x, T - τ)) (ms * -1) t :=
    hm_t.comp t hsub
  have hm_comp : HasDerivAt (fun τ => m (x, T - τ)) (-ms) t := by
    have heq : (-ms : ℝ) = ms * -1 := by ring
    rw [heq]
    exact hm_comp0
  have hwt0 : HasDerivAt (fun τ => -Real.log (m (x, T - τ))) (-(-ms / m (x, T - t))) t :=
    (hm_comp.log hne).neg
  have hwt : HasDerivAt (fun τ => -Real.log (m (x, T - τ))) (ms / m (x, T - t)) t := by
    have heq : ms / m (x, T - t) = -(-ms / m (x, T - t)) := by ring
    rw [heq]
    exact hwt0
  have hdm : DifferentiableAt ℝ (fun y => m (y, T - t)) x := hm_x.differentiableAt two_ne_zero
  have hprod_fd :
      fderiv ℝ (fun y => m (y, T - t) • b (y, T - t)) x =
        m (x, T - t) • db +
          (fderiv ℝ (fun y => m (y, T - t)) x).smulRight (b (x, T - t)) :=
    (hdm.hasFDerivAt.smul hb_x).fderiv
  have hdiv_prod :
      (∑ i : Fin d,
        ⟪fderiv ℝ (fun y => m (y, T - t) • b (y, T - t)) x (EuclideanSpace.single i 1),
          EuclideanSpace.single i 1⟫) =
        m (x, T - t) *
            (∑ i : Fin d, ⟪db (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫) +
          ⟪b (x, T - t), gradient (fun y => m (y, T - t)) x⟫ := by
    rw [hprod_fd, inner_euclid_eq_sum (b (x, T - t)), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
      real_inner_smul_left, ← EuclideanSpace.basisFun_apply, EuclideanSpace.inner_basisFun_real]
    rw [EuclideanSpace.basisFun_apply, gradient_apply_eq_fderiv_single]
    ring
  obtain ⟨_, hiff⟩ :=
    hopf_cole_iff (b := b (x, T - t))
      (c := -(∑ i : Fin d, ⟪db (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫))
      hpos hm_x hm_t
  refine ⟨hwt, ?_⟩
  rw [hdiv_prod]
  convert hiff using 2 <;> ring

end PDEBase.HamiltonJacobi

end
