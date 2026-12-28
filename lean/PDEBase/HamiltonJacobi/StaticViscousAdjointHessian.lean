/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Elliptic.StaticViscousBernstein
import AnalysisBase.Sobolev.OpenWeakCalculus

/-!
# The static adjoint estimate for the Hessian

Tran, Lemma 1.48 (`lem: new estimate in convex setting`, `chapter1-HJ.tex`, lines 2449–2468).
The second derivative of the Hamiltonian on the graph of the gradient contributes a positive
quadratic form in each row of the Hessian, up to terms controlled by the Hamiltonian on a
fixed slab. The estimates below keep this bound separate from the bounds needed for integration.
-/

set_option autoImplicit false

open MeasureTheory Filter
open PDEBase.Parabolic PDEBase.Elliptic

noncomputable section

namespace PDEBase.HamiltonJacobi

variable {n : ℕ} {w σ : Eucl n → ℝ} {H : Eucl n → Eucl n → ℝ} {ε θ : ℝ}

/-- The gradient of a coordinate derivative is the Riesz vector of a Hessian row.
Tran, Lemma 1.48, lines 2451–2454. -/
theorem staticAdjoint_gradient_sbPd (hw : ContDiff ℝ 2 w) (i : Fin n) (x : Eucl n) :
    gradient (sbPd w i) x =
      rieszSymm n (fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)) := by
  rw [← rieszSymm_gradient]
  apply congrArg (rieszSymm n)
  ext v
  exact (fderiv_fderiv_apply hw x v _).trans (fderiv_fderiv_symm hw x v _)

/-- The Euclidean squared norm of one row gives its contribution to the Frobenius sum.
Tran, Lemma 1.48, lines 2456–2468. -/
theorem staticAdjoint_hessian_row (hw : ContDiff ℝ 2 w) (i : Fin n) (x : Eucl n) :
    ‖gradient (sbPd w i) x‖ ^ 2 = ∑ j : Fin n,
      (fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2 := by
  rw [staticAdjoint_gradient_sbPd hw, norm_sq_rieszSymm]

/-- A bounded second derivative gives an integrable square for each weighted row.
Tran, Lemma 1.48, lines 2463–2468. -/
theorem staticAdjoint_hessian_row_integrable (hw : ContDiff ℝ 2 w) {K : ℝ}
    (hK : ∀ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ K) (hσ : Integrable σ) (i : Fin n) :
    Integrable (fun x => ‖gradient (sbPd w i) x‖ ^ 2 * σ x) := by
  have hc := (hw.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  simp_rw [staticAdjoint_gradient_sbPd hw, norm_rieszSymm]
  refine hσ.bdd_mul (c := K ^ 2) ?_ (Eventually.of_forall fun x => ?_)
  · exact ((hc.clm_apply continuous_const).norm.pow 2).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := (fderiv ℝ (fderiv ℝ w) x).le_of_opNorm_le (hK x)
      (EuclideanSpace.single i (1 : ℝ))
    rw [PiLp.norm_single, norm_one, mul_one] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Integrability in Lemma 1.48 (Tran, lines 2441–2447) only uses a possibly
viscosity-dependent bound on the second derivative. -/
theorem staticAdjoint_hessian_integrable (hw : ContDiff ℝ 2 w) {K : ℝ}
    (hK : ∀ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ K) (hσ : Integrable σ) :
    Integrable (fun x => (∑ i : Fin n, ∑ j : Fin n,
      (fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2) *
      σ x) := by
  simp_rw [← staticAdjoint_hessian_row hw, Finset.sum_mul]
  exact integrable_finsetSum _ fun i _ => staticAdjoint_hessian_row_integrable hw hK hσ i

/-- Restrict the derivative to momentum directions, as in the adjoint drift of Tran,
Lemma 1.48, lines 2431–2447. -/
theorem staticAdjoint_fderiv_p (hH : ContDiff ℝ 1 (hamF H)) (x p : Eucl n) :
    fderiv ℝ (H x) p = restrInr n (fderiv ℝ (hamF H) (x, p)) := by
  have hg := (hasFDerivAt_const (𝕜 := ℝ) x p).prodMk (hasFDerivAt_id p)
  exact (((hH.differentiable one_ne_zero (x, p)).hasFDerivAt).comp p hg).fderiv

/-- The momentum Hessian is the restriction of the full Hessian to momentum directions.
Tran, Lemma 1.48, lines 2451–2457. -/
theorem staticAdjoint_hessian_p (hH : ContDiff ℝ 2 (hamF H)) (x p v : Eucl n) :
    fderiv ℝ (fderiv ℝ (H x)) p v v =
      fderiv ℝ (fderiv ℝ (hamF H)) (x, p) (0, v) (0, v) := by
  have he : fderiv ℝ (H x) = fun q => restrInr n (fderiv ℝ (hamF H) (x, q)) :=
    funext (staticAdjoint_fderiv_p (hH.of_le (by norm_num)) x)
  have hg := (hasFDerivAt_const (𝕜 := ℝ) x p).prodMk (hasFDerivAt_id p)
  have hd := ((hH.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    (x, p)).hasFDerivAt
  have h := (restrInr n).hasFDerivAt.comp p (hd.comp p hg)
  rw [he]
  exact congrArg (fun L => L v v) h.fderiv

/-- The regularity needed to commute the second differentiation with the Laplacian.
Tran, Lemma 1.48, lines 2451–2454. -/
theorem staticAdjoint_sbPd_contDiff_three (hw : ContDiff ℝ 4 w) (i : Fin n) :
    ContDiff ℝ 3 (sbPd w i) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
    (hw.fderiv_right (m := 3) (by norm_num))

private theorem staticAdjoint_gradient_derivative (hw : ContDiff ℝ 2 w) (x : Eucl n) :
    HasFDerivAt (gradient w) ((rieszSymm n).comp (fderiv ℝ (fderiv ℝ w) x)) x :=
  (rieszSymm n).hasFDerivAt.comp x
    (((hw.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt)

private theorem staticAdjoint_drift (hH : ContDiff ℝ 1 (hamF H)) (x p : Eucl n)
    (L : Eucl n →L[ℝ] ℝ) :
    fderiv ℝ (hamF H) (x, p) (0, rieszSymm n L) = L (gradient (H x) p) := by
  rw [← rieszSymm_gradient, staticAdjoint_fderiv_p hH, ← inner_rieszSymm,
    real_inner_comm, inner_rieszSymm]
  rfl

/-- The equation differentiated twice in a coordinate direction. The two arguments of the
Hamiltonian Hessian include both the spatial direction and the derivative of the gradient.
Tran, Lemma 1.48, lines 2451–2454. -/
theorem staticAdjoint_hessian_identity (hH : ContDiff ℝ 2 (hamF H)) (hw : ContDiff ℝ 4 w)
    (heq : ∀ x, w x + H x (gradient w x) - ε * sbLap w x = 0) (i : Fin n) (x : Eucl n) :
    sbPd (sbPd w i) i x + fderiv ℝ (sbPd (sbPd w i) i) x (gradient (H x) (gradient w x)) -
      ε * sbLap (sbPd (sbPd w i) i) x +
      fderiv ℝ (fderiv ℝ (hamF H)) (x, gradient w x)
        (EuclideanSpace.single i 1, gradient (sbPd w i) x)
        (EuclideanSpace.single i 1, gradient (sbPd w i) x) = 0 := by
  let e : Eucl n := EuclideanSpace.single i 1
  let u := sbPd w i
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hu : ContDiff ℝ 3 u := staticAdjoint_sbPd_contDiff_three hw i
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hH1 : ContDiff ℝ 1 (hamF H) := hH.of_le (by norm_num)
  have hfirst : ∀ y, u y + fderiv ℝ (hamF H) (y, gradient w y) (e, gradient u y) -
      ε * sbLap u y = 0 := by
    intro y
    have h := static_bernstein_linearized hH1 (hw.of_le (by norm_num)) heq y i
    rw [add_assoc, ← map_add, ← staticAdjoint_gradient_sbPd hw2] at h
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using h
  have hG := (hasFDerivAt_id x).prodMk (staticAdjoint_gradient_derivative hw2 x)
  have hV := (hasFDerivAt_const e x).prodMk (staticAdjoint_gradient_derivative hu2 x)
  have hD := ((hH.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    (x, gradient w x)).hasFDerivAt
  have hM := (hD.comp x hG).clm_apply hV
  have hU := (hu.differentiable (by norm_num) x).hasFDerivAt
  have hL := (hasFDerivAt_sbLap hu x).differentiableAt.hasFDerivAt
  have hF := (hU.add hM).sub (hL.const_mul ε)
  have hz := hF.congr_of_eventuallyEq (f₁ := fun _ : Eucl n => (0 : ℝ))
    (Eventually.of_forall fun y => (hfirst y).symm)
  have hh := congrArg (fun L => L e) (hz.unique (hasFDerivAt_const (0 : ℝ) x))
  change sbPd u i x + (fderiv ℝ (hamF H) (x, gradient w x)
      (0, rieszSymm n (fderiv ℝ (fderiv ℝ u) x e)) +
    fderiv ℝ (fderiv ℝ (hamF H)) (x, gradient w x)
      (e, rieszSymm n (fderiv ℝ (fderiv ℝ w) x e)) (e, gradient u x)) -
    ε * fderiv ℝ (sbLap u) x e = 0 at hh
  have hv : rieszSymm n (fderiv ℝ (fderiv ℝ u) x e) =
      rieszSymm n (fderiv ℝ (sbPd u i) x) := (staticAdjoint_gradient_sbPd hu2 i x).symm
  have hwv : rieszSymm n (fderiv ℝ (fderiv ℝ w) x e) =
      gradient u x := (staticAdjoint_gradient_sbPd hw2 i x).symm
  rw [hv, hwv, staticAdjoint_drift hH1] at hh
  rw [sbLap_sbPd hu]
  change sbPd u i x + fderiv ℝ (sbPd u i) x (gradient (H x) (gradient w x)) -
    ε * fderiv ℝ (sbLap u) x e + _ = 0
  linarith only [hh]

private theorem staticAdjoint_mixed_bound {K : ℝ} (hθ : 0 < θ) (e v : Eucl n) (he : ‖e‖ = 1)
    (Q : Eucl n × Eucl n →L[ℝ] Eucl n × Eucl n →L[ℝ] ℝ) (hQ : ‖Q‖ ≤ K)
    (hpp : θ * ‖v‖ ^ 2 ≤ Q (0, v) (0, v)) :
    θ / 2 * ‖v‖ ^ 2 - (K + 2 * K ^ 2 / θ) ≤ Q (e, v) (e, v) := by
  have hx : ‖(e, (0 : Eucl n))‖ ≤ 1 := by simp [Prod.norm_def, he]
  have hp : ‖((0 : Eucl n), v)‖ ≤ ‖v‖ := by simp [Prod.norm_def]
  have hxx := Q.le_of_opNorm₂_le_of_le hQ hx hx
  have hxp := Q.le_of_opNorm₂_le_of_le hQ hx hp
  have hpx := Q.le_of_opNorm₂_le_of_le hQ hp hx
  simp only [Real.norm_eq_abs, mul_one, abs_le] at hxx hxp hpx
  have hy : 2 * K * ‖v‖ - θ / 2 * ‖v‖ ^ 2 ≤ 2 * K ^ 2 / θ := by
    apply (le_div_iff₀ hθ).mpr
    linarith only [sq_nonneg (θ * ‖v‖ - 2 * K)]
  have hsplit : (e, v) = (e, (0 : Eucl n)) + ((0 : Eucl n), v) := by simp
  simp only [hsplit, map_add, add_apply]
  linarith only [hxx.1, hxp.1, hpx.1, hy, hpp]

/-- The bound for the linearized operator on each diagonal entry of the Hessian.
The constant uses the slab radius and convexity constant, uniformly in the viscosity.
Tran, Lemma 1.48, lines 2455–2462. -/
theorem staticAdjoint_hessian_pointwise (hH : IsBoundedHamiltonian 3 H) (hθ : 0 < θ)
    (hconv : ∀ x p ξ : Eucl n, θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (H x)) p ξ ξ)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} {w : Eucl n → ℝ}, ContDiff ℝ 4 w →
      (∀ x, ‖gradient w x‖ ≤ R) → (∀ x, w x + H x (gradient w x) - ε * sbLap w x = 0) →
      ∀ i : Fin n, ∀ x : Eucl n,
        sbPd (sbPd w i) i x + fderiv ℝ (sbPd (sbPd w i) i) x (gradient (H x) (gradient w x)) -
          ε * sbLap (sbPd (sbPd w i) i) x + θ / 2 * ‖gradient (sbPd w i) x‖ ^ 2 ≤ C := by
  obtain ⟨_, _, K, _, _, hK, hb⟩ := hH.exists_hamBounds (by decide) hR
  refine ⟨K + 2 * K ^ 2 / θ, by positivity, ?_⟩
  intro ε w hw hG heq i x
  have hH2 : ContDiff ℝ 2 (hamF H) := hH.contDiff.of_le (by norm_num)
  have hp := hconv x (gradient w x) (gradient (sbPd w i) x)
  rw [staticAdjoint_hessian_p hH2] at hp
  have hq := staticAdjoint_mixed_bound hθ (EuclideanSpace.single i 1)
    (gradient (sbPd w i) x) (by rw [PiLp.norm_single, norm_one]) _
    (hb x _ (hG x)).2.2 hp
  linarith only [staticAdjoint_hessian_identity hH2 hw heq i x, hq]

/-- Integration by parts on a translate of the kernel bounds each diagonal source term by the
gradient bound for the solution times the total variation of the kernel.
Tran, Lemma 1.48, lines 2463–2468. -/
theorem staticAdjoint_hessian_source {r : Eucl n → ℝ} {R : ℝ} (hw : ContDiff ℝ 2 w)
    (hG : ∀ x, ‖gradient w x‖ ≤ R) (hr : ContDiff ℝ 1 r) (hrc : HasCompactSupport r)
    (i : Fin n) (y : Eucl n) :
    -(∫ x, sbPd (sbPd w i) i x * r (x + y)) ≤ R * ∫ x, ‖fderiv ℝ r x‖ := by
  let e : Eucl n := EuclideanSpace.single i 1
  let q : Eucl n → ℝ := fun x => r (x + y)
  have he : ‖e‖ = 1 := by dsimp [e]; rw [PiLp.norm_single, norm_one]
  have hu : ContDiff ℝ 1 (sbPd w i) :=
    (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp (hw.fderiv_right (m := 1) (by norm_num))
  have hq : ContDiff ℝ 1 q := hr.comp (contDiff_id.add contDiff_const)
  have hqc : HasCompactSupport q := hrc.comp_homeomorph (Homeomorph.addRight y)
  have hD := hq.continuous_fderiv one_ne_zero
  have hI : Integrable (fun x => sbPd w i x * fderiv ℝ q x e) :=
    (hu.continuous.mul (hD.clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hqc.fderiv_apply ℝ e).mul_left
  have hJ : Integrable (fun x => ‖fderiv ℝ q x‖) :=
    (hD.integrable_of_hasCompactSupport (hqc.fderiv ℝ)).norm
  have hparts := AnalysisBase.Sobolev.OpenWeak.integral_mul_fderiv_of_contDiff
    (μ := volume) hu hq hqc e
  calc
    _ = ∫ x, sbPd w i x * fderiv ℝ q x e := hparts.symm
    _ ≤ ∫ x, R * ‖fderiv ℝ q x‖ := by
      refine integral_mono hI (hJ.const_mul R) fun x => ?_
      have hR := hG x
      rw [← rieszSymm_gradient, norm_rieszSymm] at hR
      have hu' : |sbPd w i x| ≤ R := by
        change |fderiv ℝ w x e| ≤ R
        simpa only [Real.norm_eq_abs, he, mul_one] using
          (fderiv ℝ w x).le_of_opNorm_le hR e
      have hq' : |fderiv ℝ q x e| ≤ ‖fderiv ℝ q x‖ := by
        simpa only [Real.norm_eq_abs, he, mul_one] using (fderiv ℝ q x).le_opNorm e
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul hu' hq' (abs_nonneg _) ((norm_nonneg _).trans hR)
    _ = R * ∫ x, ‖fderiv ℝ r x‖ := by
      rw [integral_const_mul]
      simp only [q, fderiv_comp_add_right]
      rw [integral_add_right_eq_self (fun x => ‖fderiv ℝ r x‖) y]

private theorem staticAdjoint_row_bound {F A : Eucl n → ℝ} {R C I : ℝ}
    (hθ : 0 < θ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hI : 0 ≤ I)
    (hσ0 : ∀ x, 0 ≤ σ x) (hσ : Integrable σ) (hm : ∫ x, σ x = 1)
    (hF : Integrable (fun x => F x * σ x)) (hA : Integrable (fun x => A x * σ x))
    (hpt : ∀ x, F x + θ / 2 * A x ≤ C) (hsrc : -(∫ x, F x * σ x) ≤ R * I) :
    (∫ x, A x * σ x) ≤ (C + R) / (θ / 2) * (1 + I) := by
  have hle : (∫ x, F x * σ x + θ / 2 * (A x * σ x)) ≤ ∫ x, C * σ x := by
    refine integral_mono (hF.add (hA.const_mul _)) (hσ.const_mul _) fun x => ?_
    simpa only [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right (hpt x) (hσ0 x)
  rw [integral_add hF (hA.const_mul _), integral_const_mul, integral_const_mul, hm] at hle
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < θ / 2)).mpr
  linarith only [hle, hsrc, hR, mul_nonneg hC hI]

/-- Summing the coordinate inequalities after testing the adjoint equation gives the estimate
of Tran, Lemma 1.48, lines 2463–2468. The bound `K` is only needed for integrability. -/
theorem staticAdjoint_hessian_estimate {r : Eucl n → ℝ} {y : Eucl n} {R C K : ℝ}
    (hθ : 0 < θ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hw : ContDiff ℝ 2 w)
    (hG : ∀ x, ‖gradient w x‖ ≤ R) (hK : ∀ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ K)
    (hr : ContDiff ℝ 1 r) (hrc : HasCompactSupport r)
    (hσ0 : ∀ x, 0 ≤ σ x) (hσ : Integrable σ) (hm : ∫ x, σ x = 1)
    (hpt : ∀ i : Fin n, ∀ x : Eucl n,
      sbPd (sbPd w i) i x + fderiv ℝ (sbPd (sbPd w i) i) x (gradient (H x) (gradient w x)) -
        ε * sbLap (sbPd (sbPd w i) i) x + θ / 2 * ‖gradient (sbPd w i) x‖ ^ 2 ≤ C)
    (hpair : ∀ i : Fin n,
      Integrable (fun x => (sbPd (sbPd w i) i x +
        fderiv ℝ (sbPd (sbPd w i) i) x (gradient (H x) (gradient w x)) -
        ε * sbLap (sbPd (sbPd w i) i) x) * σ x) ∧
      (∫ x, (sbPd (sbPd w i) i x +
        fderiv ℝ (sbPd (sbPd w i) i) x (gradient (H x) (gradient w x)) -
        ε * sbLap (sbPd (sbPd w i) i) x) * σ x) = ∫ x, sbPd (sbPd w i) i x * r (x + y)) :
    (∫ x, (∑ i : Fin n, ∑ j : Fin n,
      (fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2) *
      σ x) ≤ n * ((C + R) / (θ / 2)) * (1 + ∫ x, ‖fderiv ℝ r x‖) := by
  have hA := staticAdjoint_hessian_row_integrable hw hK hσ
  have hI : 0 ≤ ∫ x, ‖fderiv ℝ r x‖ := integral_nonneg fun _ => norm_nonneg _
  simp_rw [← staticAdjoint_hessian_row hw, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hA i)]
  calc
    _ ≤ ∑ _i : Fin n, (C + R) / (θ / 2) * (1 + ∫ x, ‖fderiv ℝ r x‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      apply staticAdjoint_row_bound hθ hR hC hI hσ0 hσ hm (hpair i).1 (hA i) (hpt i)
      rw [(hpair i).2]
      exact staticAdjoint_hessian_source hw hG hr hrc i y
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- The drift in `eq: sig-ep convex` is bounded and continuously differentiable
(Tran, lines 2431–2440). -/
theorem staticAdjoint_drift_bounds (hH : IsBoundedHamiltonian 3 H) (hw : ContDiff ℝ 2 w)
    {R : ℝ} (hG : ∀ x, ‖gradient w x‖ ≤ R) :
    ContDiff ℝ 1 (fun x => gradient (H x) (gradient w x)) ∧
      ∃ B, ∀ x, ‖gradient (H x) (gradient w x)‖ ≤ B := by
  have hR := (norm_nonneg _).trans (hG 0)
  obtain ⟨_, B, _, _, _, _, hb⟩ := hH.exists_hamBounds (by decide) hR
  have hH1 : ContDiff ℝ 1 (hamF H) := hH.contDiff.of_le (by norm_num)
  have hH2 : ContDiff ℝ 2 (hamF H) := hH.contDiff.of_le (by norm_num)
  have hform (x : Eucl n) : gradient (H x) (gradient w x) =
      rieszSymm n (restrInr n (fderiv ℝ (hamF H) (x, gradient w x))) :=
    congrArg (rieszSymm n) (staticAdjoint_fderiv_p hH1 x _)
  simp_rw [hform]
  constructor
  · have hG1 : ContDiff ℝ 1 (gradient w) :=
      (rieszSymm n).contDiff.comp (hw.fderiv_right (m := 1) (by norm_num))
    have hD := hH2.fderiv_right (m := 1) (by norm_num)
    exact (rieszSymm n).contDiff.comp ((restrInr n).contDiff.comp
      (hD.comp (contDiff_id.prodMk hG1)))
  · refine ⟨B, fun x => ?_⟩
    rw [norm_rieszSymm]
    simpa only [one_mul] using (restrInr n).le_of_opNorm_le_of_le norm_restrInr_le
      (hb x _ (hG x)).2.1

/-- Bounds for a diagonal test and its gradient in terms of the second and third
derivatives of the solution (Tran, Lemma 1.48, lines 2463–2468). -/
theorem staticAdjoint_diagonal_bounds (hw : ContDiff ℝ 4 w) {K : ℝ}
    (hK : ∀ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ K) (i : Fin n)
    (hM : ∃ M, ∀ x, ‖fderiv ℝ (fderiv ℝ (sbPd w i)) x‖ ≤ M) :
    ContDiff ℝ 2 (sbPd (sbPd w i) i) ∧ (∃ B, ∀ x, |sbPd (sbPd w i) i x| ≤ B) ∧
      ∃ B, ∀ x, ‖fderiv ℝ (sbPd (sbPd w i) i) x‖ ≤ B := by
  obtain ⟨M, hM⟩ := hM
  have hu := staticAdjoint_sbPd_contDiff_three hw i
  have he : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by rw [PiLp.norm_single, norm_one]
  refine ⟨sbPd_contDiff hu i, ⟨K, fun x => ?_⟩, ⟨M, fun x => ?_⟩⟩
  · change |fderiv ℝ (sbPd w i) x (EuclideanSpace.single i 1)| ≤ K
    rw [fderiv_sbPd (hw.of_le (by norm_num))]
    simpa only [Real.norm_eq_abs, mul_one] using
      (fderiv ℝ (fderiv ℝ w) x).le_of_opNorm₂_le_of_le (hK x) he he
  · rw [← norm_rieszSymm, rieszSymm_gradient, staticAdjoint_gradient_sbPd
      (hu.of_le (by norm_num)), norm_rieszSymm]
    simpa only [mul_one] using
      (fderiv ℝ (fderiv ℝ (sbPd w i)) x).le_of_opNorm_le_of_le (hM x) he

/-- Cauchy–Schwarz against a probability density, proved by integrating the nonnegative
square of the function minus its weighted mean (Tran, Theorem 1.47, lines 2489–2491). -/
private theorem staticAdjoint_weighted_sq {f : Eucl n → ℝ} (hf : Continuous f)
    (hσ0 : ∀ x, 0 ≤ σ x) (hσ : Integrable σ) (hm : ∫ x, σ x = 1)
    (h2 : Integrable (fun x => (f x) ^ 2 * σ x)) :
    Integrable (fun x => f x * σ x) ∧ (∫ x, f x * σ x) ^ 2 ≤ ∫ x, (f x) ^ 2 * σ x := by
  have h1 : Integrable (fun x => f x * σ x) := by
    refine (h2.add hσ).mono' (hf.aestronglyMeasurable.mul hσ.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    change ‖f x * σ x‖ ≤ f x ^ 2 * σ x + σ x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hσ0 x)]
    have hx : |f x| ≤ f x ^ 2 + 1 := by nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)]
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hx (hσ0 x)
  let a := ∫ x, f x * σ x
  have hle : (∫ x, 2 * a * (f x * σ x)) ≤ ∫ x, (f x) ^ 2 * σ x + a ^ 2 * σ x := by
    refine integral_mono (h1.const_mul _) (h2.add (hσ.const_mul _)) fun x => ?_
    change 2 * a * (f x * σ x) ≤ f x ^ 2 * σ x + a ^ 2 * σ x
    linarith only [mul_nonneg (sq_nonneg (f x - a)) (hσ0 x)]
  rw [integral_add h2 (hσ.const_mul _), integral_const_mul, integral_const_mul, hm] at hle
  refine ⟨h1, ?_⟩
  dsimp only [a] at hle
  linarith only [hle]

/-- The Hessian estimate implies the weighted bound on the Laplacian used for the
viscosity derivative in Tran, Theorem 1.47 (`Rate of convergence for static problem convex`,
`chapter1-HJ.tex`, lines 2487–2491). The trace contributes a factor `√n`. -/
theorem staticAdjoint_laplacian_bound {r : Eucl n → ℝ} {C : ℝ} (hw : ContDiff ℝ 3 w)
    (hσ0 : ∀ x, 0 ≤ σ x) (hσ : Integrable σ) (hm : ∫ x, σ x = 1) (hC : 0 ≤ C)
    (hhess : Integrable (fun x => (∑ i : Fin n, ∑ j : Fin n,
      (fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2) *
        σ x) ∧
      (∫ x, (∑ i : Fin n, ∑ j : Fin n,
        (fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2) *
        σ x) ≤ C * (1 + ∫ x, ‖fderiv ℝ r x‖)) :
    Integrable (fun x => sbLap w x * σ x) ∧
      |∫ x, sbLap w x * σ x| ≤ Real.sqrt (n * C) * Real.sqrt (1 + ∫ x, ‖fderiv ℝ r x‖) := by
  let A : Eucl n → ℝ := fun x => (∑ i : Fin n, ∑ j : Fin n,
    (fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2) * σ x
  have hL : Continuous (sbLap w) :=
    continuous_iff_continuousAt.mpr fun x => (hasFDerivAt_sbLap hw x).continuousAt
  have htrace (x : Eucl n) : sbLap w x ^ 2 * σ x ≤ (n : ℝ) * A x := by
    have h := sbLap_sq_le hw x
    simp_rw [fderiv_sbPd hw] at h
    rw [Finset.sum_comm] at h
    exact (mul_le_mul_of_nonneg_right h (hσ0 x)).trans_eq (mul_assoc _ _ _)
  have hA : Integrable (fun x => (n : ℝ) * A x) := hhess.1.const_mul _
  have h2 : Integrable (fun x => sbLap w x ^ 2 * σ x) := by
    refine hA.mono' ((hL.pow 2).aestronglyMeasurable.mul hσ.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hσ0 x))]
    exact htrace x
  obtain ⟨h1, hsq⟩ := staticAdjoint_weighted_sq hL hσ0 hσ hm h2
  refine ⟨h1, ?_⟩
  have hle := hsq.trans (integral_mono h2 hA htrace)
  rw [integral_const_mul] at hle
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity : 0 ≤ (n : ℝ) * C), mul_assoc]
  exact Real.sqrt_le_sqrt (hle.trans (mul_le_mul_of_nonneg_left hhess.2 (Nat.cast_nonneg n)))

end PDEBase.HamiltonJacobi

end
