/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.EuclideanLaplacian

/-!
# Bochner's identity and Bernstein's identity for the gradient norm squared

Following D. A. Gomes, E. A. Pimentel, and V. Voskanyan, *Regularity Theory for Mean-Field Game
Systems* (2016), Section 3.3 (Lemma 3.10 and equation (3.19), printed pp. 25–26), we prove on
`EuclideanSpace ℝ (Fin d)` the local differential identities for `y ↦ ‖gradient u y‖ ^ 2`:

* `PDEBase.HamiltonJacobi.hasFDerivAt_norm_gradient_sq`: first derivative of `‖gradient u ·‖ ^ 2`
  at a `C^2` point (Lemma 3.10 proof, printed pp. 25–26);
* `PDEBase.HamiltonJacobi.laplacian_norm_gradient_sq`: Bochner's pointwise identity for the
  Laplacian of `‖gradient u ·‖ ^ 2` at a `C^3` point (Lemma 3.10 / eq. (3.19), printed pp. 25–26);
* `PDEBase.HamiltonJacobi.bernstein_identity_stationary_hj`: Bernstein's pointwise identity for
  solutions of the stationary quadratic Hamilton–Jacobi equation (eq. (3.19), printed p. 26).
-/

open Filter Topology Laplacian
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.HamiltonJacobi

private lemma norm_gradient_sq_eq_sum {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient u y‖ ^ 2 = ∑ j : Fin d, (fderiv ℝ u y (EuclideanSpace.single j 1)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gradient_apply_eq_fderiv_single]

private lemma hasFDerivAt_fderiv_apply_const {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : ContDiffAt ℝ 2 g x) (v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y => fderiv ℝ g y v) ((fderiv ℝ (fderiv ℝ g) x).flip v) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)

private lemma fderiv_fderiv_apply_const {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : ContDiffAt ℝ 2 g x) (v w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => fderiv ℝ g y v) x w = fderiv ℝ (fderiv ℝ g) x w v := by
  rw [(hasFDerivAt_fderiv_apply_const hg v).fderiv]
  rfl

/-- **First derivative of `‖gradient u ·‖ ^ 2`** (Gomes–Pimentel–Voskanyan 2016, Lemma 3.10 proof,
Section 3.3, printed pp. 25–26). If `u` is `C^2` at `x`, then `y ↦ ‖gradient u y‖ ^ 2` is Fréchet
differentiable at `x` with derivative `2 • D²u(x)(gradient u x, ·)`. -/
theorem hasFDerivAt_norm_gradient_sq {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    HasFDerivAt (fun y => ‖gradient u y‖ ^ 2)
      ((2 : ℝ) • fderiv ℝ (fderiv ℝ u) x (gradient u x)) x := by
  have hterm : ∀ j : Fin d,
      HasFDerivAt (fun y => (fderiv ℝ u y (EuclideanSpace.single j 1)) ^ 2)
        ((2 * fderiv ℝ u x (EuclideanSpace.single j 1)) •
          (fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single j 1)) x := by
    intro j
    have hj := hasFDerivAt_fderiv_apply_const hu (EuclideanSpace.single j 1)
    convert hj.mul hj using 1
    · ext y; simp only [Pi.mul_apply]; ring
    · ext ξ
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun j _ => hterm j
  have hsymm : IsSymmSndFDerivAt ℝ u x := hu.isSymmSndFDerivAt (by simp)
  have hgrad_repr :
      gradient u x = ∑ j : Fin d, (gradient u x j) • EuclideanSpace.single j 1 := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (gradient u x)).symm
  convert hsum using 1
  · ext y
    rw [Finset.sum_apply, norm_gradient_sq_eq_sum]
  · ext ξ
    rw [smul_apply, smul_eq_mul, hsymm.eq (gradient u x) ξ]
    conv_lhs => rw [hgrad_repr]
    rw [map_sum, Finset.mul_sum]
    simp only [sum_apply, smul_apply, map_smul,
      smul_eq_mul, ContinuousLinearMap.flip_apply, gradient_apply_eq_fderiv_single]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

private lemma laplacian_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hF : ∀ j ∈ s, ContDiffAt ℝ 2 (F j) x) :
    Δ (fun y => ∑ j ∈ s, F j y) x = ∑ j ∈ s, Δ (F j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [InnerProductSpace.laplacian_const]
  | insert a t hat ih =>
      have ha : ContDiffAt ℝ 2 (F a) x := hF a (Finset.mem_insert_self a t)
      have ht_mem : ∀ j ∈ t, ContDiffAt ℝ 2 (F j) x :=
        fun j hj => hF j (Finset.mem_insert_of_mem hj)
      have ht : ContDiffAt ℝ 2 (fun y => ∑ j ∈ t, F j y) x := ContDiffAt.sum ht_mem
      have hfun :
          (fun y => ∑ j ∈ insert a t, F j y) = F a + fun y => ∑ j ∈ t, F j y := by
        ext y
        exact Finset.sum_insert hat
      rw [hfun, ha.laplacian_add ht, Finset.sum_insert hat, ih ht_mem]

private lemma laplacian_sq {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y => (g y) ^ 2) x =
      2 * (∑ i : Fin d, (fderiv ℝ g x (EuclideanSpace.single i 1)) ^ 2) +
        2 * g x * Δ g x := by
  have hev : ∀ᶠ y in 𝓝 x, fderiv ℝ (fun z => (g z) ^ 2) y = (2 * g y) • fderiv ℝ g y := by
    filter_upwards [hg.eventually (by simp)] with y hy
    have hdy : DifferentiableAt ℝ g y := hy.differentiableAt two_ne_zero
    have hsq : HasFDerivAt (fun z => (g z) ^ 2) ((2 * g y) • fderiv ℝ g y) y := by
      convert hdy.hasFDerivAt.mul hdy.hasFDerivAt using 1
      · ext z; simp only [Pi.mul_apply]; ring
      · ext ξ
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
    exact hsq.fderiv
  have hfd2_eq :
      fderiv ℝ (fderiv ℝ (fun z => (g z) ^ 2)) x =
        fderiv ℝ (fun y => (2 * g y) • fderiv ℝ g y) x :=
    Filter.EventuallyEq.fderiv_eq hev
  have hdg : DifferentiableAt ℝ g x := hg.differentiableAt two_ne_zero
  have hdfg : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hc : HasFDerivAt (fun y => 2 * g y) ((2 : ℝ) • fderiv ℝ g x) x :=
    hdg.hasFDerivAt.const_mul 2
  have hprod :
      HasFDerivAt (fun y => (2 * g y) • fderiv ℝ g y)
        ((2 * g x) • fderiv ℝ (fderiv ℝ g) x +
          ((2 : ℝ) • fderiv ℝ g x).smulRight (fderiv ℝ g x)) x :=
    hc.smul hdfg.hasFDerivAt
  have hprod_fd :
      fderiv ℝ (fun y => (2 * g y) • fderiv ℝ g y) x =
        (2 * g x) • fderiv ℝ (fderiv ℝ g) x +
          ((2 : ℝ) • fderiv ℝ g x).smulRight (fderiv ℝ g x) :=
    hprod.fderiv
  rw [laplacian_eq_sum_fderiv_euclidean, laplacian_eq_sum_fderiv_euclidean, hfd2_eq, hprod_fd,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

private lemma laplacian_fderiv_apply_eq_fderiv_laplacian {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 3 u x) (j : Fin d) :
    Δ (fun y => fderiv ℝ u y (EuclideanSpace.single j 1)) x =
      fderiv ℝ (Δ u) x (EuclideanSpace.single j 1) := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun k => EuclideanSpace.single k 1
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le (by norm_num)
  have hgj : ContDiffAt ℝ 2 (fun y => fderiv ℝ u y (e j)) x :=
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hgi : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y => fderiv ℝ u y (e i)) x :=
    fun i => (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hgii_diff : ∀ i : Fin d,
      DifferentiableAt ℝ (fun y => fderiv ℝ (fderiv ℝ u) y (e i) (e i)) x := by
    intro i
    have hc1 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ u)) x :=
      (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
    exact ((hc1.clm_apply contDiffAt_const).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hlap_fun : Δ u = fun y => ∑ i : Fin d, fderiv ℝ (fderiv ℝ u) y (e i) (e i) := by
    ext y
    exact laplacian_eq_sum_fderiv_euclidean u y
  rw [laplacian_eq_sum_fderiv_euclidean, hlap_fun, fderiv_fun_sum fun i _ => hgii_diff i, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hev_gji :
      (fun y => fderiv ℝ (fun z => fderiv ℝ u z (e j)) y (e i)) =ᶠ[𝓝 x]
        fun y => fderiv ℝ (fun z => fderiv ℝ u z (e i)) y (e j) := by
    filter_upwards [hu.eventually (by simp)] with y hy
    have hy2 : ContDiffAt ℝ 2 u y := hy.of_le (by norm_num)
    have hsymm_y : IsSymmSndFDerivAt ℝ u y := hy2.isSymmSndFDerivAt (by simp)
    rw [fderiv_fderiv_apply_const hy2 (e j) (e i), fderiv_fderiv_apply_const hy2 (e i) (e j),
      hsymm_y.eq (e i) (e j)]
  have hev_gii :
      (fun y => fderiv ℝ (fun z => fderiv ℝ u z (e i)) y (e i)) =ᶠ[𝓝 x]
        fun y => fderiv ℝ (fderiv ℝ u) y (e i) (e i) := by
    filter_upwards [hu.eventually (by simp)] with y hy
    have hy2 : ContDiffAt ℝ 2 u y := hy.of_le (by norm_num)
    exact fderiv_fderiv_apply_const hy2 (e i) (e i)
  have h1 :
      fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ u z (e j))) x (e i) (e i) =
        fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ u z (e j)) y (e i)) x (e i) :=
    (fderiv_fderiv_apply_const hgj (e i) (e i)).symm
  have h2 :
      fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ u z (e j)) y (e i)) x (e i) =
        fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ u z (e i)) y (e j)) x (e i) := by
    rw [Filter.EventuallyEq.fderiv_eq hev_gji]
  have hsymm_gi : IsSymmSndFDerivAt ℝ (fun z => fderiv ℝ u z (e i)) x :=
    (hgi i).isSymmSndFDerivAt (by simp)
  have h3 :
      fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ u z (e i)) y (e j)) x (e i) =
        fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ u z (e i)) y (e i)) x (e j) := by
    rw [fderiv_fderiv_apply_const (hgi i) (e j) (e i),
      fderiv_fderiv_apply_const (hgi i) (e i) (e j), hsymm_gi.eq (e i) (e j)]
  have h4 :
      fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ u z (e i)) y (e i)) x (e j) =
        fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y (e i) (e i)) x (e j) := by
    rw [Filter.EventuallyEq.fderiv_eq hev_gii]
  exact h1.trans (h2.trans (h3.trans h4))

/-- **Bochner's pointwise identity on `EuclideanSpace ℝ (Fin d)`** (Gomes–Pimentel–Voskanyan 2016,
Lemma 3.10 / Section 3.3, eq. (3.19), printed pp. 25–26). For any function `u` that is `C^3` at
`x`, the Laplacian of `‖gradient u ·‖ ^ 2` at `x` equals twice the squared Frobenius norm of the
Hessian of `u` at `x` plus `2 * ⟪gradient u x, gradient (Δ u) x⟫`. -/
theorem laplacian_norm_gradient_sq {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 3 u x) :
    Δ (fun y => ‖gradient u y‖ ^ 2) x =
      2 * (∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) ^ 2) +
      2 * ⟪gradient u x, gradient (Δ u) x⟫ := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun k => EuclideanSpace.single k 1
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le (by norm_num)
  have hgj : ∀ j : Fin d, ContDiffAt ℝ 2 (fun y => fderiv ℝ u y (e j)) x :=
    fun j => (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hgjsq : ∀ j : Fin d, ContDiffAt ℝ 2 (fun y => (fderiv ℝ u y (e j)) ^ 2) x :=
    fun j => (hgj j).pow 2
  have hnorm_fun :
      (fun y => ‖gradient u y‖ ^ 2) = fun y => ∑ j : Fin d, (fderiv ℝ u y (e j)) ^ 2 := by
    ext y
    exact norm_gradient_sq_eq_sum u y
  rw [hnorm_fun, laplacian_finset_sum Finset.univ (fun j y => (fderiv ℝ u y (e j)) ^ 2)
    (fun j _ => hgjsq j)]
  have hstep :
      (∑ j : Fin d, Δ (fun y => (fderiv ℝ u y (e j)) ^ 2) x) =
        (∑ j : Fin d, 2 * ∑ i : Fin d, (fderiv ℝ (fderiv ℝ u) x (e i) (e j)) ^ 2) +
          ∑ j : Fin d, 2 * fderiv ℝ u x (e j) * fderiv ℝ (Δ u) x (e j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [laplacian_sq (hgj j), laplacian_fderiv_apply_eq_fderiv_laplacian hu j]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_fderiv_apply_const hu2 (e j) (e i)]
  have hsecond :
      (∑ j : Fin d, 2 * fderiv ℝ u x (e j) * fderiv ℝ (Δ u) x (e j)) =
        2 * ⟪gradient u x, gradient (Δ u) x⟫ := by
    rw [inner_euclid_eq_sum (gradient u x) (gradient (Δ u) x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gradient_apply_eq_fderiv_single, gradient_apply_eq_fderiv_single]
    dsimp [e]
    ring
  rw [hstep, ← Finset.mul_sum, Finset.sum_comm, hsecond]

/-- **Bernstein's pointwise identity for the stationary quadratic Hamilton–Jacobi equation**
(Gomes–Pimentel–Voskanyan 2016, Lemma 3.10 / Section 3.3, eq. (3.19), printed pp. 25–26). If `u`
is `C^3` at `x`, `V` has gradient `dV` at `x`, and `-Δ u + ‖gradient u ·‖ ^ 2 / 2 + V = Hbar`
holds in a neighborhood of `x`, then `v(y) := ‖gradient u y‖ ^ 2` satisfies
`-Δ v(x) + 2 |D²u(x)|² + ⟪gradient u x, gradient v x⟫ + 2 ⟪gradient u x, dV⟫ = 0`. -/
theorem bernstein_identity_stationary_hj {d : ℕ} {u V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x dV : EuclideanSpace ℝ (Fin d)} {Hbar : ℝ}
    (hu : ContDiffAt ℝ 3 u x) (hV : HasGradientAt V dV x)
    (hhj : ∀ᶠ y in 𝓝 x, -Δ u y + ‖gradient u y‖ ^ 2 / 2 + V y = Hbar) :
    -Δ (fun y => ‖gradient u y‖ ^ 2) x +
      2 * (∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) ^ 2) +
      ⟪gradient u x, gradient (fun y => ‖gradient u y‖ ^ 2) x⟫ +
      2 * ⟪gradient u x, dV⟫ = 0 := by
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le (by norm_num)
  have hv_diff : DifferentiableAt ℝ (fun y => ‖gradient u y‖ ^ 2) x :=
    (hasFDerivAt_norm_gradient_sq hu2).differentiableAt
  have hv_grad : HasGradientAt (fun y => ‖gradient u y‖ ^ 2)
      (gradient (fun y => ‖gradient u y‖ ^ 2) x) x :=
    hv_diff.hasGradientAt
  have hev_lap :
      Δ u =ᶠ[𝓝 x] fun y => (1 / 2 : ℝ) * ‖gradient u y‖ ^ 2 + V y - Hbar := by
    filter_upwards [hhj] with y hy
    linarith
  have hgrad_rhs :
      HasGradientAt (fun y => (1 / 2 : ℝ) * ‖gradient u y‖ ^ 2 + V y - Hbar)
        ((1 / 2 : ℝ) • gradient (fun y => ‖gradient u y‖ ^ 2) x + dV) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun y => (1 / 2 : ℝ) * ‖gradient u y‖ ^ 2)
        ((1 / 2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (gradient (fun y => ‖gradient u y‖ ^ 2) x)) x :=
      hv_grad.hasFDerivAt.const_mul (1 / 2 : ℝ)
    have h2 : HasFDerivAt (fun y => (1 / 2 : ℝ) * ‖gradient u y‖ ^ 2 + V y - Hbar)
        (((1 / 2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (gradient (fun y => ‖gradient u y‖ ^ 2) x) +
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) dV) - 0) x :=
      (h1.add hV.hasFDerivAt).sub (hasFDerivAt_const Hbar x)
    simpa [map_add, map_smul] using h2
  have hgrad_lap :
      gradient (Δ u) x =
        (1 / 2 : ℝ) • gradient (fun y => ‖gradient u y‖ ^ 2) x + dV :=
    (hgrad_rhs.congr_of_eventuallyEq hev_lap).gradient
  rw [laplacian_norm_gradient_sq hu, hgrad_lap, inner_add_right, real_inner_smul_right]
  ring

end PDEBase.HamiltonJacobi

end
