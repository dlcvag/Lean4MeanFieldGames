/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.QuadraticBarrier
import PDEBase.SecondOrderTest

/-!
# Maximum and comparison principles on the whole space for static viscous equations

This file proves the maximum principle on `ℝⁿ` for bounded `C²` solutions of the linear equation
`λ w + b · Dw - ε Δw ≤ f`, the comparison principle for the static viscous Hamilton–Jacobi equation
`w + H(x, Dw) = ε Δw`, and the sup bound `sup |u| ≤ sup_x |H(x, 0)|`. The book (H. V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter1-HJ.tex`) works with "the unique
bounded, smooth solution" of this equation in the exercise at lines 1431 to 1435 (label
`1.5 pt1`) and in Section 1.12 at lines 2252 to 2254 (label `Lec11Svarepsilon`) and proves
neither the uniqueness nor the bound.

**Convention.** `w : EuclideanSpace ℝ (Fin n) → ℝ` is `C²`, `Dw` is `fderiv ℝ w` (or `gradient`),
and `Δw (x) = ∑ i, D²w(x)(eᵢ, eᵢ)`, as in the other files of `PDEBase/Elliptic/`.

## The proof

The book gives no proof. The maximum principle is proved directly. If `w` is bounded above, then
for `δ > 0` the function `w - δ (1 + |x|²)` tends to `-∞` at infinity, hence attains its maximum at
a point `r`, where `Dw(r) = 2 δ r` and `D²w(r)(e, e) ≤ 2 δ |e|²` (by
`hessian_apply_self_nonpos_of_isLocalMax`). Inserting this in the inequality at `r` and using
`2 |r| |b| - λ |r|² ≤ |b|² / λ` gives `λ (w - δ (1 + |x|²)) ≤ M + δ (|B|² / λ + 2 ε n)` everywhere,
and `δ → 0` gives `λ w ≤ M`. The drift `b` is only assumed bounded, not continuous.

The comparison principle applies this to `w = u - v` with `λ = 1` and a drift `b` built pointwise
from `H`: `b · (Du - Dv) = H(x, Du) - H(x, Dv)`, `|b| ≤ L`, and `b = 0` where `Du = Dv`.

## Main declarations

* `PDEBase.Elliptic.whole_space_maximum_principle`, `whole_space_maximum_principle_iSup`,
  `whole_space_maximum_principle_solution`
* `PDEBase.Elliptic.static_viscous_comparison`, `static_viscous_unique`
* `PDEBase.Elliptic.static_viscous_sup_bound`, `static_viscous_sup_bound_iSup`
-/

open Set Filter Topology InnerProductSpace Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Elliptic

section Core

/-- **Core of the whole-space maximum principle.** If `w` is `C²`, bounded above on `ℝⁿ`, and
`λ w + b · Dw - ε Δw ≤ M` everywhere (`λ, ε > 0`, `b` bounded), then `λ w ≤ M`. -/
private theorem core_max {n : ℕ} {ε : ℝ} (hε : 0 < ε) {lam : ℝ} (hlam : 0 < lam)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (hb : ∀ x, ‖b x‖ ≤ B) (hw : ContDiff ℝ 2 w) {A : ℝ} (hA : ∀ x, w x ≤ A) {M : ℝ}
    (hsub : ∀ x, lam * w x + fderiv ℝ w x (b x) -
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) ≤ M) :
    ∀ x, lam * w x ≤ M := by
  intro p
  refine le_of_forall_pos_le_add fun e he => ?_
  have hB0 : 0 ≤ |B| := abs_nonneg B
  set C : ℝ := |B| ^ 2 / lam + 2 * ε * n with hC
  have hC0 : 0 ≤ C := by positivity
  set C' : ℝ := C + lam * (1 + ‖p‖ ^ 2) with hC'
  have hC'0 : 0 ≤ C' := by positivity
  set δ : ℝ := e / (C' + 1) with hδ
  have hδpos : 0 < δ := div_pos he (by linarith)
  have hδC : δ * C' ≤ e := by
    have : δ * (C' + 1) = e := by rw [hδ]; field_simp
    nlinarith
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => w y - δ * (1 + ‖y‖ ^ 2)
  -- decay at infinity
  set R : ℝ := |A - w 0| / δ + 1 with hR
  have hR1 : 1 ≤ R := by
    have : 0 ≤ |A - w 0| / δ := by positivity
    linarith
  have hout : ∀ y : EuclideanSpace ℝ (Fin n), R < ‖y‖ → g y < g 0 := by
    intro y hy
    have h1 : |A - w 0| / δ < ‖y‖ := by linarith
    have h2 : |A - w 0| < ‖y‖ * δ := (div_lt_iff₀ hδpos).mp h1
    have hy1 : 1 < ‖y‖ := by linarith
    have h3 : ‖y‖ < ‖y‖ ^ 2 := by nlinarith
    have h4 : δ * ‖y‖ < δ * ‖y‖ ^ 2 := mul_lt_mul_of_pos_left h3 hδpos
    have h5 := le_abs_self (A - w 0)
    have h6 := hA y
    change w y - δ * (1 + ‖y‖ ^ 2) < w 0 - δ * (1 + ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2)
    simp only [norm_zero]
    nlinarith
  have hgc : Continuous g := by
    change Continuous fun y : EuclideanSpace ℝ (Fin n) => w y - δ * (1 + ‖y‖ ^ 2)
    have := hw.continuous
    fun_prop
  obtain ⟨r, hrC, hrmax⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMaxOn
    ⟨0, by simp; linarith⟩ hgc.continuousOn
  have hglob : ∀ y, g y ≤ g r := by
    intro y
    by_cases hy : ‖y‖ ≤ R
    · exact hrmax (mem_closedBall_zero_iff.mpr hy)
    · have h1 := hout y (not_le.mp hy)
      have h2 : g 0 ≤ g r := hrmax (by simp; linarith)
      linarith
  -- the maximum point
  set κ : ℝ := δ with hκ
  have hfc : ContDiff ℝ 2 w := hw
  have hqc : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) => κ * (1 + ‖y‖ ^ 2)) :=
    contDiff_quad κ
  have hGmax : IsLocalMax g r := Filter.Eventually.of_forall hglob
  have hGc : ContDiffAt ℝ 2 g r := (hfc.sub hqc).contDiffAt
  have hfd0 : fderiv ℝ g r = 0 := hGmax.fderiv_eq_zero
  have hfd : fderiv ℝ w r =
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => κ * (1 + ‖y‖ ^ 2)) r := by
    have h1 : fderiv ℝ g r = fderiv ℝ w r -
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => κ * (1 + ‖y‖ ^ 2)) r :=
      fderiv_sub (hfc.differentiable (by simp) r) (hqc.differentiable (by simp) r)
    rw [hfd0] at h1
    exact sub_eq_zero.mp h1.symm
  have hDw : ∀ v, fderiv ℝ w r v = 2 * κ * ⟪r, v⟫ := fun v => by
    rw [hfd, fderiv_quad_apply]
  have hhess : ∀ e : EuclideanSpace ℝ (Fin n), fderiv ℝ (fderiv ℝ w) r e e ≤ 2 * κ * ⟪e, e⟫ := by
    intro e
    have h1 := PDEBase.hessian_apply_self_nonpos_of_isLocalMax hGc hGmax e
    have h2 := fderiv_fderiv_sub_apply' hfc hqc r e e
    rw [show g = fun z => w z - κ * (1 + ‖z‖ ^ 2) from rfl, h2, fderiv_fderiv_quad_apply] at h1
    linarith
  have hΔ : ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) r (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) ≤ 2 * κ * n := by
    calc _ ≤ ∑ _i : Fin n, 2 * κ := Finset.sum_le_sum fun i _ => by
          have := hhess (EuclideanSpace.single i 1)
          simpa using this
      _ = 2 * κ * n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hdrift : -(2 * κ * ‖r‖ * |B|) ≤ fderiv ℝ w r (b r) := by
    rw [hDw]
    have h1 := abs_real_inner_le_norm r (b r)
    have h2 : ‖b r‖ ≤ |B| := (hb _).trans (le_abs_self B)
    have h3 : |⟪r, b r⟫| ≤ ‖r‖ * |B| := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    have h4 := neg_abs_le ⟪r, b r⟫
    nlinarith
  have hS := hsub r
  have hs0 := norm_nonneg r
  have hquad : 2 * ‖r‖ * |B| - lam * ‖r‖ ^ 2 ≤ |B| ^ 2 / lam := by
    rw [le_div_iff₀ hlam]
    nlinarith [sq_nonneg (lam * ‖r‖ - |B|)]
  -- `lam * g r ≤ M + δ * C`
  have hgr : lam * g r ≤ M + δ * C := by
    have e1 : lam * g r = lam * w r - lam * δ * (1 + ‖r‖ ^ 2) := by
      change lam * (w r - δ * (1 + ‖r‖ ^ 2)) = _
      ring
    have e2 : δ * C = δ * (|B| ^ 2 / lam) + δ * (2 * ε * n) := by rw [hC]; ring
    have h1 : lam * w r ≤ M + 2 * κ * ‖r‖ * |B| + ε * (2 * κ * n) := by
      have := mul_le_mul_of_nonneg_left hΔ hε.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left hquad hδpos.le
    nlinarith
  have hpg : lam * g p ≤ lam * g r := mul_le_mul_of_nonneg_left (hglob p) hlam.le
  have : lam * w p = lam * g p + lam * δ * (1 + ‖p‖ ^ 2) := by
    change lam * w p = lam * (w p - δ * (1 + ‖p‖ ^ 2)) + _
    ring
  have h4 : lam * w p ≤ M + δ * C' := by
    rw [hC']
    nlinarith
  linarith

end Core

section LinearPrinciples

/-- **Maximum principle on `ℝⁿ` for linear equations.**
Source: not stated in the book, which uses it as "the unique bounded, smooth solution"
(`chapter1-HJ.tex`, exercise at lines 1431 to 1435, label `1.5 pt1`, and lines 2252 to 2254, label
`Lec11Svarepsilon`).

Let `ε > 0`, `λ > 0`, let `b` be a bounded vector field on `ℝⁿ` (no continuity assumed), and let
`w` be `C²` and bounded above with `λ w + b · Dw - ε Δw ≤ f` where `f ≤ M`. Then `λ w ≤ M`,
that is `λ sup w ≤ sup f` for `M = sup f` (see `whole_space_maximum_principle_iSup`). -/
theorem whole_space_maximum_principle {n : ℕ} {ε : ℝ} (hε : 0 < ε) {lam : ℝ} (hlam : 0 < lam)
    {w f : EuclideanSpace ℝ (Fin n) → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (hb : ∀ x, ‖b x‖ ≤ B) (hw : ContDiff ℝ 2 w) (hbdd : BddAbove (range w))
    {M : ℝ} (hf : ∀ x, f x ≤ M)
    (hsub : ∀ x, lam * w x + fderiv ℝ w x (b x) -
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) ≤ f x) :
    ∀ x, lam * w x ≤ M := by
  obtain ⟨A, hA⟩ := hbdd
  exact core_max hε hlam hb hw (A := A) (fun x => hA ⟨x, rfl⟩) fun x => (hsub x).trans (hf x)

/-- **Maximum principle on `ℝⁿ`, in the form `λ sup w ≤ sup f`.** Source: as for
`whole_space_maximum_principle`. -/
theorem whole_space_maximum_principle_iSup {n : ℕ} {ε : ℝ} (hε : 0 < ε) {lam : ℝ}
    (hlam : 0 < lam)
    {w f : EuclideanSpace ℝ (Fin n) → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (hb : ∀ x, ‖b x‖ ≤ B) (hw : ContDiff ℝ 2 w) (hbdd : BddAbove (range w))
    (hfb : BddAbove (range f))
    (hsub : ∀ x, lam * w x + fderiv ℝ w x (b x) -
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) ≤ f x) :
    lam * (⨆ x, w x) ≤ ⨆ x, f x := by
  have h := whole_space_maximum_principle hε hlam hb hw hbdd (M := ⨆ x, f x)
    (fun x => le_ciSup hfb x) hsub
  have h2 : (⨆ x, w x) ≤ (⨆ x, f x) / lam :=
    ciSup_le fun x => by rw [le_div_iff₀ hlam]; linarith [h x]
  rw [le_div_iff₀ hlam] at h2
  linarith

/-- **Two-sided maximum principle for a bounded solution.** Source: as for
`whole_space_maximum_principle`. If `w` is `C²` and bounded and solves
`λ w + b · Dw - ε Δw = f` with `b` bounded and `|f| ≤ M`, then `|w| ≤ M / λ`. -/
theorem whole_space_maximum_principle_solution {n : ℕ} {ε : ℝ} (hε : 0 < ε) {lam : ℝ}
    (hlam : 0 < lam)
    {w f : EuclideanSpace ℝ (Fin n) → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {B : ℝ}
    (hb : ∀ x, ‖b x‖ ≤ B) (hw : ContDiff ℝ 2 w) (hbdd : BddAbove (range w) ∧ BddBelow (range w))
    {M : ℝ} (hf : ∀ x, |f x| ≤ M)
    (heq : ∀ x, lam * w x + fderiv ℝ w x (b x) -
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) = f x) :
    ∀ x, |w x| ≤ M / lam := by
  have hup := whole_space_maximum_principle hε hlam hb hw hbdd.1 (M := M)
    (fun x => (abs_le.mp (hf x)).2) fun x => (heq x).le
  have hdown : ∀ x, lam * (-w x) ≤ M := by
    obtain ⟨D, hD⟩ := hbdd.2
    refine core_max (w := fun y => -w y) hε hlam hb hw.neg (A := -D) ?_ ?_
    · intro x
      have := hD ⟨x, rfl⟩
      change -w x ≤ -D
      linarith
    · intro x
      have hfn : fderiv ℝ (fun y => -w y) = -fderiv ℝ w := by
        ext y v
        simp [fderiv_fun_neg]
      have h := heq x
      have h2 := (abs_le.mp (hf x)).1
      simp only [hfn, fderiv_neg, neg_apply, fderiv_fun_neg, mul_neg,
        Finset.sum_neg_distrib]
      linarith
  intro x
  have h1 : -M / lam ≤ w x := by
    rw [div_le_iff₀ hlam]; linarith [hdown x]
  have h2 : w x ≤ M / lam := by
    rw [le_div_iff₀ hlam]; linarith [hup x]
  rw [neg_div] at h1
  exact abs_le.mpr ⟨h1, h2⟩

end LinearPrinciples

section StaticViscous

/-- **Comparison principle for the static viscous Hamilton–Jacobi equation on `ℝⁿ`.**
Source: not stated in the book, which refers to "the unique bounded, smooth solution" of
`u + H(x, Du) = ε Δu` (`chapter1-HJ.tex`, lines 1431 to 1435, label `1.5 pt1`, and lines 2252 to
2254, label `Lec11Svarepsilon`).

Let `ε > 0` and let `H(x, p)` be Lipschitz in `p` on `ℝⁿ × B̄(0, R)`, uniformly in `x`, for every
`R`. Let `u`, `v` be `C²`, bounded, with bounded gradient, `u` a subsolution and `v` a supersolution
of `w + H(x, Dw) = ε Δw` in `ℝⁿ`. Then `u ≤ v`.

The book assumes `H ∈ C²` and `H, D_pH ∈ BUC(ℝⁿ × B(0, R))` for every `R` (line 1425 to 1426);
only the Lipschitz bound in `p` is used here, and it follows from a bound of `D_pH`. The proof
applies `whole_space_maximum_principle` to `w = u - v` with `λ = 1` and `f = 0`, where
`b · (Du - Dv) = H(x, Du) - H(x, Dv)` and `|b| ≤ L`, `b` built pointwise (no continuity of `b`). -/
theorem static_viscous_comparison {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ∀ R : ℝ, ∃ L : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, |H x p - H x q| ≤ L * ‖p - q‖)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu_bdd : ∃ C : ℝ, ∀ x, |u x| ≤ C) (hv_bdd : ∃ C : ℝ, ∀ x, |v x| ≤ C)
    (hu_grad : ∃ G : ℝ, ∀ x, ‖gradient u x‖ ≤ G) (hv_grad : ∃ G : ℝ, ∀ x, ‖gradient v x‖ ≤ G)
    (hu_sub : ∀ x, u x + H x (gradient u x) -
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) ≤ 0)
    (hv_super : ∀ x, 0 ≤ v x + H x (gradient v x) -
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)) :
    ∀ x, u x ≤ v x := by
  obtain ⟨Cu, hCu⟩ := hu_bdd
  obtain ⟨Cv, hCv⟩ := hv_bdd
  obtain ⟨Gu, hGu⟩ := hu_grad
  obtain ⟨Gv, hGv⟩ := hv_grad
  obtain ⟨L, hL⟩ := hH (max Gu Gv)
  have hex : ∀ x, ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ ≤ max L 0 ∧
      ⟪gradient u x - gradient v x, c⟫ = H x (gradient u x) - H x (gradient v x) := by
    intro x
    refine exists_drift_vector _ _ _ L ?_
    exact hL x _ (mem_closedBall_zero_iff.mpr ((hGu x).trans (le_max_left _ _))) _
      (mem_closedBall_zero_iff.mpr ((hGv x).trans (le_max_right _ _)))
  choose b hb hbe using hex
  have key := core_max (w := fun x => u x - v x) (b := b) (B := max L 0) (A := Cu + Cv) (M := 0)
    hε one_pos hb (hu.sub hv) (fun x => by
      have h1 := (abs_le.mp (hCu x)).2
      have h2 := (abs_le.mp (hCv x)).1
      change u x - v x ≤ Cu + Cv
      linarith) (fun x => by
      have hd : fderiv ℝ (fun y => u y - v y) x = fderiv ℝ u x - fderiv ℝ v x :=
        fderiv_fun_sub (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)
      have hsum : ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u y - v y)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
          (∑ i : Fin n, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1)) -
          ∑ i : Fin n, fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => fderiv_fderiv_sub_apply' hu hv x _ _
      have h3 : fderiv ℝ u x (b x) - fderiv ℝ v x (b x) =
          H x (gradient u x) - H x (gradient v x) := by
        rw [← hbe x, inner_sub_left, inner_gradient_eq, inner_gradient_eq]
      have h1 := hu_sub x
      have h2 := hv_super x
      rw [hd, hsum, sub_apply]
      linarith)
  intro x
  have := key x
  linarith

/-- **Uniqueness of bounded solutions with bounded gradient.** Source: as for
`static_viscous_comparison`. Two `C²` bounded solutions with bounded gradients of
`w + H(x, Dw) = ε Δw` in `ℝⁿ` coincide. -/
theorem static_viscous_unique {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ∀ R : ℝ, ∃ L : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, |H x p - H x q| ≤ L * ‖p - q‖)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu_bdd : ∃ C : ℝ, ∀ x, |u x| ≤ C) (hv_bdd : ∃ C : ℝ, ∀ x, |v x| ≤ C)
    (hu_grad : ∃ G : ℝ, ∀ x, ‖gradient u x‖ ≤ G) (hv_grad : ∃ G : ℝ, ∀ x, ‖gradient v x‖ ≤ G)
    (hu_eq : ∀ x, u x + H x (gradient u x) -
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) = 0)
    (hv_eq : ∀ x, v x + H x (gradient v x) -
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) = 0) :
    ∀ x, u x = v x := fun x =>
  le_antisymm
    (static_viscous_comparison hε hH hu hv hu_bdd hv_bdd hu_grad hv_grad
      (fun x => (hu_eq x).le) (fun x => (hv_eq x).ge) x)
    (static_viscous_comparison hε hH hv hu hv_bdd hu_bdd hv_grad hu_grad
      (fun x => (hv_eq x).le) (fun x => (hu_eq x).ge) x)

/-- **The sup bound.** Source: as for `static_viscous_comparison` (the bound is used with the
solution `uᵋ` in Section 1.12, `chapter1-HJ.tex`, lines 2252 to 2254). If `u` is a `C²` bounded
solution with bounded gradient of `w + H(x, Dw) = ε Δw` in `ℝⁿ` and `|H(x, 0)| ≤ C` for all `x`,
then `|u| ≤ C`. -/
theorem static_viscous_sup_bound {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ∀ R : ℝ, ∃ L : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, |H x p - H x q| ≤ L * ‖p - q‖)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_bdd : ∃ C : ℝ, ∀ x, |u x| ≤ C) (hu_grad : ∃ G : ℝ, ∀ x, ‖gradient u x‖ ≤ G)
    (hu_eq : ∀ x, u x + H x (gradient u x) -
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) = 0)
    {C : ℝ} (hC : ∀ x, |H x 0| ≤ C) :
    ∀ x, |u x| ≤ C := by
  have hcst : ∀ c : ℝ, ContDiff ℝ 2 (fun _ : EuclideanSpace ℝ (Fin n) => c) := fun c =>
    contDiff_const
  have hcst_bdd : ∀ c : ℝ, ∃ C : ℝ, ∀ _x : EuclideanSpace ℝ (Fin n), |c| ≤ C := fun c =>
    ⟨|c|, fun _ => le_rfl⟩
  have hcst_grad : ∀ c : ℝ, ∃ G : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖gradient (fun _ : EuclideanSpace ℝ (Fin n) => c) x‖ ≤ G := fun c =>
    ⟨0, fun x => by simp [gradient]⟩
  have hcst_op : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      c + H x (gradient (fun _ : EuclideanSpace ℝ (Fin n) => c) x) -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) => c)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = c + H x 0 := by
    intro c x
    simp [gradient]
  intro x
  rw [abs_le]
  constructor
  · -- `-C ≤ u` : the constant `-C` is a subsolution
    exact static_viscous_comparison hε hH (hcst (-C)) hu (hcst_bdd (-C)) hu_bdd (hcst_grad (-C))
      hu_grad (fun y => by
        rw [hcst_op]
        have := (abs_le.mp (hC y)).2
        linarith) (fun y => (hu_eq y).ge) x
  · exact static_viscous_comparison hε hH hu (hcst C) hu_bdd (hcst_bdd C) hu_grad (hcst_grad C)
      (fun y => (hu_eq y).le) (fun y => by
        rw [hcst_op]
        have := (abs_le.mp (hC y)).1
        linarith) x

/-- **The sup bound, in the form `sup |u| ≤ sup_x |H(x, 0)|`.** Source: as for
`static_viscous_sup_bound`. When `x ↦ |H(x, 0)|` is bounded, `|u x| ≤ ⨆ y, |H y 0|`. -/
theorem static_viscous_sup_bound_iSup {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ∀ R : ℝ, ∃ L : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, |H x p - H x q| ≤ L * ‖p - q‖)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_bdd : ∃ C : ℝ, ∀ x, |u x| ≤ C) (hu_grad : ∃ G : ℝ, ∀ x, ‖gradient u x‖ ≤ G)
    (hu_eq : ∀ x, u x + H x (gradient u x) -
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) = 0)
    (hCb : BddAbove (range fun x => |H x 0|)) :
    ∀ x, |u x| ≤ ⨆ y, |H y 0| :=
  static_viscous_sup_bound hε hH hu hu_bdd hu_grad hu_eq (fun y => le_ciSup hCb y)

end StaticViscous

end PDEBase.Elliptic
