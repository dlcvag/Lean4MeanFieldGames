/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Elliptic.WholeSpaceComparison
import PDEBase.Parabolic.ViscousHJBernstein

/-!
# The Bernstein bound for the static viscous Hamilton–Jacobi equation

Packet `TRAN-STATIC-VISCOUS`, item A.  This is the exercise `Berstein_method_static` of
H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter1-HJ.tex`, lines 1417
to 1437), the a priori gradient bound for a bounded smooth solution of
`u + H(x, Du) = ε Δu` in `ℝⁿ`, the input of Corollary 1.28 (lines 1441 to 1445).

## Statement

`static_viscous_bernstein`.  Let `ε > 0` with `ε n ≤ 1`, let `H` be `C¹` on `ℝⁿ × ℝⁿ`, and let
`u ∈ C³(ℝⁿ)` be bounded with bounded gradient, `‖Du‖ ≤ G`, and
`u + H(x, Du) = ε Δu` everywhere.  Suppose

* `‖∇_p H(x, Du(x))‖ ≤ B` for every `x` (a bounded drift, used only qualitatively);
* `|H(x, 0)| ≤ K` for every `x`, and `p ↦ H(x, p)` is Lipschitz on balls, uniformly in `x`
  (the hypothesis of the existing sup bound `static_viscous_sup_bound`);
* `Φ(x, Du(x)) ≥ -c₀` for every `x`, with `Φ(x, p) = ½ H(x, p)² + D_xH(x, p) · p`.

Then `|u| ≤ K` and `|Du|² ≤ K² + c₀` on `ℝⁿ`.  The constants do not depend on `ε`, `G`, `B`.

## The route

`ψ = ½ |Du|²` is `C²`, and the equation differentiated in the direction `eᵢ`, multiplied by
`∂ᵢ u` and summed, gives, with `b = ∇_p H(x, Du)`,

`2 ψ + b · Dψ + D_xH · Du - ε Δψ = -ε |D²u|²`   (`static_bernstein_identity`).

Then `ε |D²u|² ≥ ε (Δu)² / n ≥ ε² (Δu)² = (u + H)² ≥ ½ H² - u²` (`bern_alg`, where `ε n ≤ 1`
is used) gives

`2 ψ + b · Dψ - ε Δψ + Φ(x, Du) ≤ u²`   (`static_bernstein_pointwise`),

so `2 ψ + b · Dψ - ε Δψ ≤ K² + c₀`.  The whole-space maximum principle with zeroth-order
coefficient `2` (`whole_space_maximum_principle`, bounded drift, `ψ` bounded above) gives
`2 ψ ≤ K² + c₀`.  No maximum point is used, so the book's difficulty of the point at infinity
does not arise.

## Where `ε n ≤ 1` enters

Only in `bern_alg` (the middle inequality `ε / n ≥ ε²`).  The exercise states `ε ∈ (0, 1)`, but
the proof needs `ε ≤ 1/n`; the statement of the exercise is not proved for `n ≥ 2` and
`ε ∈ (1/n, 1)` by this argument (see `paper_registry/misprints/Tran2021.md`).

## Differences from the book

* `H ∈ C¹` suffices (the book: `C²` and the BUC conditions; the owner's plan: `C³`).  Only the
  bound of `D_pH` along `Du` and the lower bound of `Φ` along `Du` are used, so the hypotheses are
  stated along the given solution; `static_viscous_bernstein_coercive` derives them from
  `IsBoundedHamiltonian 2 H` and the book's coercivity `IsCoercivePhi H` (`Φ → ∞`).
* The a priori form: `u` is a hypothesis (existence is a later packet).
* Weaker coercivity: `Φ ≥ -c₀` (bounded below) suffices; the book's `Φ → ∞` implies it.

## Main declarations

* `static_bernstein_linearized`, `static_bernstein_identity`, `static_bernstein_pointwise`
* `static_viscous_bernstein`, `static_viscous_bernstein_coercive`
-/

open Set Filter Topology InnerProductSpace Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Elliptic

open PDEBase.Parabolic

section Calculus

variable {n : ℕ} {u : Eucl n → ℝ}

/-- The derivative of `y ↦ Df(y) w` is `D²f(·) w`, for `f ∈ C²`. -/
theorem hasFDerivAt_fderiv_apply {f : Eucl n → ℝ} (hf : ContDiff ℝ 2 f) (x w : Eucl n) :
    HasFDerivAt (fun y => fderiv ℝ f y w) ((fderiv ℝ (fderiv ℝ f) x).flip w) x := by
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    (((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x).hasFDerivAt
  have := hD.clm_apply (hasFDerivAt_const w x)
  convert this using 1
  ext v
  simp

theorem fderiv_fderiv_apply {f : Eucl n → ℝ} (hf : ContDiff ℝ 2 f) (x v w : Eucl n) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = fderiv ℝ (fderiv ℝ f) x v w := by
  rw [(hasFDerivAt_fderiv_apply hf x w).fderiv]
  rfl

/-- Symmetry of the second derivative of a `C²` function. -/
theorem fderiv_fderiv_symm {f : Eucl n → ℝ} (hf : ContDiff ℝ 2 f) (x v w : Eucl n) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
  (hf.contDiffAt.isSymmSndFDerivAt (by simp)) v w

/-- The partial derivatives `∂ᵢ u`. -/
def sbPd (u : Eucl n → ℝ) (i : Fin n) : Eucl n → ℝ :=
  fun y => fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ))

theorem sbPd_contDiff (hu : ContDiff ℝ 3 u) (i : Fin n) : ContDiff ℝ 2 (sbPd u i) := by
  have h : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (m := 2) (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp h

theorem fderiv_sbPd (hu : ContDiff ℝ 3 u) (i : Fin n) (x v : Eucl n) :
    fderiv ℝ (sbPd u i) x v = fderiv ℝ (fderiv ℝ u) x v (EuclideanSpace.single i 1) :=
  fderiv_fderiv_apply (hu.of_le (by norm_num)) x v _

/-- The Laplacian of `u`, in the form used throughout `PDEBase/Elliptic/`. -/
def sbLap (u : Eucl n → ℝ) (y : Eucl n) : ℝ :=
  ∑ j : Fin n, fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)

theorem hasFDerivAt_sbLap (hu : ContDiff ℝ 3 u) (x : Eucl n) :
    HasFDerivAt (sbLap u) (∑ j : Fin n,
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        ((ContinuousLinearMap.apply ℝ (Eucl n →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x))) x := by
  have hD2 : HasFDerivAt (fderiv ℝ (fderiv ℝ u)) (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) x :=
    (((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  have hj : ∀ j ∈ (Finset.univ : Finset (Fin n)), HasFDerivAt
      (fun y => fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        ((ContinuousLinearMap.apply ℝ (Eucl n →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x))) x := fun j _ =>
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp x
      ((ContinuousLinearMap.apply ℝ (Eucl n →L[ℝ] ℝ)
        (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp x hD2)
  exact HasFDerivAt.fun_sum hj

theorem fderiv_sbLap_apply (hu : ContDiff ℝ 3 u) (x v : Eucl n) :
    fderiv ℝ (sbLap u) x v = ∑ j : Fin n, fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := by
  rw [(hasFDerivAt_sbLap hu x).fderiv]
  simp

/-- Differentiation commutes with the Laplacian: `Δ(∂ᵢ u) = ∂ᵢ(Δ u)` for `u ∈ C³`. -/
theorem sbLap_sbPd (hu : ContDiff ℝ 3 u) (i : Fin n) (x : Eucl n) :
    sbLap (sbPd u i) x = fderiv ℝ (sbLap u) x (EuclideanSpace.single i 1) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  rw [fderiv_sbLap_apply hu]
  unfold sbLap
  refine Finset.sum_congr rfl fun j _ => ?_
  have hgi : ContDiff ℝ 2 (sbPd u i) := sbPd_contDiff hu i
  have hhj : ContDiff ℝ 2 (sbPd u j) := sbPd_contDiff hu j
  -- `D²gᵢ(eⱼ, eⱼ) = ∂ⱼ (Dgᵢ · eⱼ)`
  have e1 : fderiv ℝ (fderiv ℝ (sbPd u i)) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) =
      fderiv ℝ (fun y => fderiv ℝ (sbPd u i) y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) := (fderiv_fderiv_apply hgi x _ _).symm
  -- `Dgᵢ(y) eⱼ = Dhⱼ(y) eᵢ`, with `hⱼ = ∂ⱼ u`
  have e2 : (fun y => fderiv ℝ (sbPd u i) y (EuclideanSpace.single j 1)) =
      fun y => fderiv ℝ (sbPd u j) y (EuclideanSpace.single i 1) := by
    funext y
    rw [fderiv_sbPd hu, fderiv_sbPd hu]
    exact fderiv_fderiv_symm hu2 y _ _
  rw [e1, e2, fderiv_fderiv_apply hhj, fderiv_fderiv_symm hhj x,
    ← fderiv_fderiv_apply hhj]
  have e3 : (fun y => fderiv ℝ (sbPd u j) y (EuclideanSpace.single j 1)) =
      fun y => fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := by
    funext y
    exact fderiv_sbPd hu j y _
  rw [e3]
  have hdiag : HasFDerivAt
      (fun y => fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        ((ContinuousLinearMap.apply ℝ (Eucl n →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x))) x :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp x
      ((ContinuousLinearMap.apply ℝ (Eucl n →L[ℝ] ℝ)
        (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp x
        ((((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
          (by norm_num)).differentiable (by norm_num) x).hasFDerivAt))
  rw [hdiag.fderiv]
  simp

end Calculus

section Identity

variable {n : ℕ} {u : Eucl n → ℝ} {H : Eucl n → Eucl n → ℝ} {ε : ℝ}

/-- The function `ψ = ½ ∑ᵢ (∂ᵢ u)²`, that is, `½ |Du|²` (`sbPsi_eq`). -/
def sbPsi (u : Eucl n → ℝ) : Eucl n → ℝ := halfSumSq (sbPd u)

theorem sbPsi_eq (x : Eucl n) : sbPsi u x = 1 / 2 * ‖gradient u x‖ ^ 2 := by
  have : gradient u x = rieszSymm n (fderiv ℝ u x) := rfl
  rw [this, norm_sq_rieszSymm]
  rfl

theorem sbPsi_contDiff (hu : ContDiff ℝ 3 u) : ContDiff ℝ 2 (sbPsi u) :=
  contDiff_halfSumSq (sbPd_contDiff hu)

/-- **The equation differentiated in the direction `eᵢ`.**  If `u ∈ C³` solves
`u + H(x, Du) = ε Δu` everywhere and `H ∈ C¹`, then
`∂ᵢ u + D_xH · eᵢ + D_pH · D(∂ᵢ u) = ε Δ(∂ᵢ u)`, where `M = D H(x, Du(x))`,
`D_pH · D(∂ᵢ u) = M (0, ∇(∂ᵢ u))`. -/
theorem static_bernstein_linearized (hH : ContDiff ℝ 1 (hamF H)) (hu : ContDiff ℝ 3 u)
    (heq : ∀ y, u y + H y (gradient u y) - ε * sbLap u y = 0) (x : Eucl n) (i : Fin n) :
    sbPd u i x + fderiv ℝ (hamF H) (x, gradient u x) (EuclideanSpace.single i 1, 0) +
      fderiv ℝ (hamF H) (x, gradient u x)
        (0, rieszSymm n (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1))) -
      ε * sbLap (sbPd u i) x = 0 := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hD1 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    (((hu2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x).hasFDerivAt
  have hgrad : HasFDerivAt (gradient u)
      ((rieszSymm n).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    (rieszSymm n).hasFDerivAt.comp x hD1
  have hpair := (hasFDerivAt_id x).prodMk hgrad
  have hHd : HasFDerivAt (hamF H) (fderiv ℝ (hamF H) (x, gradient u x)) (x, gradient u x) :=
    (hH.differentiable (by simp) _).hasFDerivAt
  have hcomp := hHd.comp x hpair
  have hu1 : HasFDerivAt u (fderiv ℝ u x) x := (hu2.differentiable (by norm_num) x).hasFDerivAt
  have hlap := hasFDerivAt_sbLap hu x
  have hF := (hu1.add hcomp).sub (hlap.const_mul ε)
  have hz := HasFDerivAt.congr_of_eventuallyEq hF (f₁ := fun _ : Eucl n => (0 : ℝ))
    (Eventually.of_forall fun y => (heq y).symm)
  have h0 := (hasFDerivAt_const (0 : ℝ) x).unique hz
  have h1 := congrArg (fun L => L (EuclideanSpace.single i (1 : ℝ))) h0
  simp only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.apply_apply, smul_eq_mul] at h1
  have h2 : ((EuclideanSpace.single i (1 : ℝ) : Eucl n),
      rieszSymm n (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1))) =
      ((EuclideanSpace.single i (1 : ℝ) : Eucl n), (0 : Eucl n)) +
        ((0 : Eucl n), rieszSymm n (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1))) := by
    simp
  rw [h2, map_add] at h1
  have h3 : ∑ j : Fin n, fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = sbLap (sbPd u i) x := by
    rw [sbLap_sbPd hu, fderiv_sbLap_apply hu]
  change fderiv ℝ u x (EuclideanSpace.single i 1) + _ + _ - ε * _ = 0
  rw [← h3]
  linarith

/-- `(Δu)² ≤ n |D²u|²`. -/
theorem sbLap_sq_le (hu : ContDiff ℝ 3 u) (x : Eucl n) :
    sbLap u x ^ 2 ≤ n * ∑ i : Fin n, ∑ j : Fin n,
      (fderiv ℝ (sbPd u i) x (EuclideanSpace.single j 1)) ^ 2 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1))
  rw [Finset.card_univ, Fintype.card_fin] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg n))
  have := Finset.single_le_sum (f := fun j : Fin n =>
    (fderiv ℝ (sbPd u i) x (EuclideanSpace.single j 1)) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  simp only [fderiv_sbPd hu] at this ⊢
  exact this

/-- **The identity behind the static Bernstein bound.**  With `ψ = ½ |Du|²`,
`b = D_pH(x, Du)` and `Φ(x, p) = ½ H² + D_xH · p`:
`2 ψ + b · Dψ - ε Δψ + (Φ(x, Du) - ½ H(x, Du)²) = -ε |D²u|²`.
Source: the computation of Step 2 of Theorem 1.25 (`chapter1-HJ.tex`, lines 1346 to 1366)
with `u_t = 0` and `λ = 1`, which the book leaves as an exercise (lines 1417 to 1437). -/
theorem static_bernstein_identity (hH : ContDiff ℝ 1 (hamF H)) (hu : ContDiff ℝ 3 u)
    (heq : ∀ y, u y + H y (gradient u y) - ε * sbLap u y = 0) (x : Eucl n) :
    2 * sbPsi u x + fderiv ℝ (sbPsi u) x
        (rieszSymm n (restrInr n (fderiv ℝ (hamF H) (x, gradient u x)))) -
      ε * ∑ j : Fin n, fderiv ℝ (fderiv ℝ (sbPsi u)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single j 1) +
      (hjPhi H x (gradient u x) - 1 / 2 * H x (gradient u x) ^ 2) =
    -(ε * ∑ i : Fin n, ∑ j : Fin n,
      (fderiv ℝ (sbPd u i) x (EuclideanSpace.single j 1)) ^ 2) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hgC : ∀ i, ContDiff ℝ 2 (sbPd u i) := sbPd_contDiff hu
  set M := fderiv ℝ (hamF H) (x, gradient u x) with hM
  set b : Eucl n := rieszSymm n (restrInr n M) with hb
  have hq : ∀ i : Fin n, M (0, rieszSymm n (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)))
      = fderiv ℝ (sbPd u i) x b := by
    intro i
    have h1 : M (0, rieszSymm n (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1))) =
        inner ℝ b (rieszSymm n (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1))) := by
      rw [hb, inner_rieszSymm]
      rfl
    rw [h1, real_inner_comm, inner_rieszSymm, fderiv_sbPd hu, fderiv_fderiv_symm hu2]
  have hlin := fun i => static_bernstein_linearized hH hu heq x i
  have hsum := sum_alg (fun i => sbPd u i x) (fun _ => (0 : ℝ))
    (fun i => sbLap (sbPd u i) x) (fun i => fderiv ℝ (sbPd u i) x b)
    (fun i => M (EuclideanSpace.single i 1, 0)) ε 1
  have hz : ∑ i : Fin n, sbPd u i x * ((0 : ℝ) - ε * sbLap (sbPd u i) x + 1 * sbPd u i x +
      (fderiv ℝ (sbPd u i) x b + M (EuclideanSpace.single i 1, 0))) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have := hlin i
      rw [hq i] at this
      simp only [← hM] at this
      rw [show (0 : ℝ) - ε * sbLap (sbPd u i) x + 1 * sbPd u i x +
        (fderiv ℝ (sbPd u i) x b + M (EuclideanSpace.single i 1, 0)) = 0 by linarith, mul_zero]
  rw [hz] at hsum
  have hM2 := hjPhi_sum H x (fderiv ℝ u x)
  have hPhi : hjPhi H x (gradient u x) - 1 / 2 * H x (gradient u x) ^ 2 =
      ∑ i : Fin n, sbPd u i x * M (EuclideanSpace.single i 1, 0) := by
    have : gradient u x = rieszSymm n (fderiv ℝ u x) := rfl
    unfold hjPhi
    rw [this, hM2, add_sub_cancel_left]
    rfl
  have hLap : ∑ j : Fin n, fderiv ℝ (fderiv ℝ (sbPsi u)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single j 1) =
      ∑ i : Fin n, sbPd u i x * sbLap (sbPd u i) x +
        ∑ i : Fin n, ∑ j : Fin n, (fderiv ℝ (sbPd u i) x (EuclideanSpace.single j 1)) ^ 2 := by
    have hT2 := fun v : Eucl n => fderiv_fderiv_halfSumSq_apply hgC x v
    simp only [sbPsi, hT2, Finset.sum_add_distrib]
    unfold sbLap
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i => (fderiv ℝ (sbPd u i) x (EuclideanSpace.single j 1)) ^ 2)]
    rw [Finset.sum_comm (f := fun j i => sbPd u i x * fderiv ℝ (fderiv ℝ (sbPd u i)) x
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1))]
    exact add_comm _ _
  have hdψ : fderiv ℝ (sbPsi u) x b = ∑ i : Fin n, sbPd u i x * fderiv ℝ (sbPd u i) x b :=
    fderiv_halfSumSq_apply hgC x b
  have hpsi : sbPsi u x = 1 / 2 * ∑ i : Fin n, (sbPd u i x) ^ 2 := rfl
  rw [hLap, hdψ, hpsi, hPhi]
  have hsq : ∑ i : Fin n, sbPd u i x ^ 2 = ∑ i : Fin n, sbPd u i x * sbPd u i x :=
    Finset.sum_congr rfl fun i _ => by ring
  simp only [mul_zero, Finset.sum_const_zero, zero_sub, one_mul] at hsum
  rw [hsq]
  linarith

/-- **The static Bernstein inequality, pointwise.**  If moreover `ε n ≤ 1`, then
`2 ψ + b · Dψ - ε Δψ + Φ(x, Du) ≤ u²` everywhere.  The hypothesis `ε n ≤ 1` is used in
`bern_alg`, which is the only place. -/
theorem static_bernstein_pointwise (hn : 0 < n) (hε : 0 < ε) (hεn : ε * n ≤ 1)
    (hH : ContDiff ℝ 1 (hamF H)) (hu : ContDiff ℝ 3 u)
    (heq : ∀ y, u y + H y (gradient u y) - ε * sbLap u y = 0) (x : Eucl n) :
    2 * sbPsi u x + fderiv ℝ (sbPsi u) x
        (rieszSymm n (restrInr n (fderiv ℝ (hamF H) (x, gradient u x)))) -
      ε * ∑ j : Fin n, fderiv ℝ (fderiv ℝ (sbPsi u)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single j 1) + hjPhi H x (gradient u x) ≤ u x ^ 2 := by
  have hid := static_bernstein_identity hH hu heq x
  have hlap := sbLap_sq_le hu x
  have key := bern_alg (ε := ε) (N := (n : ℝ)) (Nat.cast_pos.mpr hn) hε hεn hlap
    (s := u x) (H := H x (gradient u x)) (by linarith [heq x])
  linarith [hid, key]

end Identity

section Main

variable {n : ℕ} {u : Eucl n → ℝ} {H : Eucl n → Eucl n → ℝ} {ε : ℝ}

/-- **The a priori bound for the static viscous equation (the exercise before Corollary 1.28).**
Source: `chapter1-HJ.tex`, exercise `Berstein_method_static`, lines 1417 to 1437 (the equation
`1.5 pt1`); the book states it for `ε ∈ (0, 1)` and leaves the proof to the reader.

Let `ε > 0`, `ε n ≤ 1`, `H ∈ C¹` and Lipschitz in `p` on balls uniformly in `x`, `u ∈ C³`
bounded with `‖Du‖ ≤ G`, solving `u + H(x, Du) = ε Δu` on `ℝⁿ`.  Assume `‖D_pH(x, Du)‖ ≤ B`,
`|H(x, 0)| ≤ K` and `Φ(x, Du(x)) ≥ -c₀`.  Then `|u| ≤ K` and `|Du|² ≤ K² + c₀`.

Differences from the book: `ε n ≤ 1` instead of `ε ∈ (0, 1)` (misprint, see the module
docstring); `H ∈ C¹` plus bounds along the solution instead of `C²` with BUC conditions;
`Φ ≥ -c₀` instead of `Φ → ∞` (see `static_viscous_bernstein_coercive`); the solution is a
hypothesis; the bound is explicit. -/
theorem static_viscous_bernstein (hn : 0 < n) (hε : 0 < ε) (hεn : ε * n ≤ 1)
    (hH : ContDiff ℝ 1 (hamF H))
    (hHL : ∀ R : ℝ, ∃ L : ℝ, ∀ x : Eucl n, ∀ p ∈ closedBall (0 : Eucl n) R,
      ∀ q ∈ closedBall (0 : Eucl n) R, |H x p - H x q| ≤ L * ‖p - q‖)
    (hu : ContDiff ℝ 3 u) (hu_bdd : ∃ C : ℝ, ∀ x, |u x| ≤ C)
    {G : ℝ} (hG : ∀ x, ‖gradient u x‖ ≤ G)
    {B : ℝ} (hB : ∀ x, ‖restrInr n (fderiv ℝ (hamF H) (x, gradient u x))‖ ≤ B)
    (heq : ∀ x, u x + H x (gradient u x) -
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) = 0)
    {K c₀ : ℝ} (hK : ∀ x, |H x 0| ≤ K) (hΦ : ∀ x, -c₀ ≤ hjPhi H x (gradient u x)) :
    (∀ x, |u x| ≤ K) ∧ ∀ x, ‖gradient u x‖ ^ 2 ≤ K ^ 2 + c₀ := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hsup : ∀ x, |u x| ≤ K :=
    PDEBase.Elliptic.static_viscous_sup_bound hε hHL hu2 hu_bdd ⟨G, hG⟩ heq hK
  refine ⟨hsup, ?_⟩
  have hmax := whole_space_maximum_principle (n := n) (ε := ε) hε (lam := 2) two_pos
    (w := sbPsi u) (f := fun _ => K ^ 2 + c₀)
    (b := fun x => rieszSymm n (restrInr n (fderiv ℝ (hamF H) (x, gradient u x)))) (B := B)
    (fun x => by rw [norm_rieszSymm]; exact hB x) (sbPsi_contDiff hu)
    ⟨G ^ 2 / 2, by
      rintro _ ⟨x, rfl⟩
      rw [sbPsi_eq]
      have h0 := norm_nonneg (gradient u x)
      nlinarith [hG x]⟩
    (M := K ^ 2 + c₀) (fun _ => le_rfl) (fun x => by
      have h1 := static_bernstein_pointwise hn hε hεn hH hu heq x
      have h2 := hΦ x
      have h3 : u x ^ 2 ≤ K ^ 2 := by
        have := hsup x
        nlinarith [abs_nonneg (u x), sq_abs (u x)]
      linarith)
  intro x
  have := hmax x
  rw [sbPsi_eq] at this
  linarith

/-- **The static Bernstein bound under the book's coercivity.**  For a Hamiltonian with
`IsBoundedHamiltonian 3 H` and `Φ → ∞` (`IsCoercivePhi H`, the book's third condition of
`con:H-static`), there are constants `K`, `c₀`, depending on `H` only, such that every bounded
`C³` solution of the static viscous equation with bounded gradient and `ε n ≤ 1` satisfies
`|u| ≤ K` and `|Du|² ≤ K² + c₀`: a bound independent of `ε`, as the exercise asks. -/
theorem static_viscous_bernstein_coercive (hn : 0 < n) (hH : IsBoundedHamiltonian 3 H)
    (hc : IsCoercivePhi H) :
    ∃ K c₀ : ℝ, ∀ {ε : ℝ}, 0 < ε → ε * n ≤ 1 → ∀ {u : Eucl n → ℝ}, ContDiff ℝ 3 u →
      (∃ C : ℝ, ∀ x, |u x| ≤ C) → (∃ G : ℝ, ∀ x, ‖gradient u x‖ ≤ G) →
      (∀ x, u x + H x (gradient u x) -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) = 0) →
      (∀ x, |u x| ≤ K) ∧ ∀ x, ‖gradient u x‖ ^ 2 ≤ K ^ 2 + c₀ := by
  obtain ⟨K0, K1, K2, hK0, -, -, hb0⟩ := hH.exists_hamBounds (k := 3) (by norm_num)
    (le_refl (0 : ℝ))
  obtain ⟨R₀, hR₀, hcoer⟩ := hc 0
  obtain ⟨D0, D1, D2, -, hD1, -, hbR⟩ := hH.exists_hamBounds (k := 3) (by norm_num) hR₀
  refine ⟨K0, D1 * R₀, fun {ε} hε hεn {u} hu hbdd hgrad heq => ?_⟩
  obtain ⟨G, hG⟩ := hgrad
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  obtain ⟨E0, E1, E2, -, hE1, -, hbG⟩ := hH.exists_hamBounds (k := 3) (by norm_num) hG0
  refine static_viscous_bernstein hn hε hεn (hH.contDiff.of_le (by norm_num))
    hH.lipschitz_ball hu hbdd hG (B := E1) (fun x => ?_) heq (fun x => ?_) (fun x => ?_)
  · have hM := (hbG x (gradient u x) (hG x)).2.1
    calc ‖restrInr n (fderiv ℝ (hamF H) (x, gradient u x))‖
        ≤ ‖restrInr n‖ * ‖fderiv ℝ (hamF H) (x, gradient u x)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖fderiv ℝ (hamF H) (x, gradient u x)‖ :=
          mul_le_mul_of_nonneg_right norm_restrInr_le (norm_nonneg _)
      _ ≤ E1 := by linarith
  · exact (hb0 x 0 (by simp)).1.trans' (by simp)
  · set p := gradient u x with hp
    have hR0 : 0 ≤ D1 * R₀ := mul_nonneg hD1 hR₀
    by_cases h : R₀ ≤ ‖p‖
    · have := hcoer x p h
      linarith
    · push Not at h
      have hM := (hbR x p h.le).2.1
      have h1 : |fderiv ℝ (hamF H) (x, p) (p, 0)| ≤ D1 * R₀ := by
        calc |fderiv ℝ (hamF H) (x, p) (p, 0)| = ‖fderiv ℝ (hamF H) (x, p) (p, 0)‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ (hamF H) (x, p)‖ * ‖((p : Eucl n), (0 : Eucl n))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ D1 * R₀ := by
              have : ‖((p : Eucl n), (0 : Eucl n))‖ = ‖p‖ := by simp [Prod.norm_def]
              rw [this]
              exact mul_le_mul hM h.le (norm_nonneg _) hD1
      have h2 := (abs_le.mp h1).1
      unfold hjPhi
      nlinarith [sq_nonneg (H x p)]

end Main

end PDEBase.Elliptic

end
