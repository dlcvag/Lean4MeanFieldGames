/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.WeakMaximumPrinciple

/-!
# Maximum principle and uniqueness for the Cauchy problem of the heat equation

This file proves the maximum principle on `ℝⁿ × [0, T]` under quadratic exponential growth and the
resulting Tychonoff-class uniqueness theorem for the Cauchy problem of the inhomogeneous heat
equation, following L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.3.3, Theorems 6 and
7 (printed pp. 57–59).

## Main declarations

* `PDEBase.Parabolic.heat_cauchy_maximum_principle`: Evans §2.3.3, Theorem 6
  (`Heat-Cauchy-Maximum-Principle`).
* `PDEBase.Parabolic.heat_cauchy_uniqueness`: Evans §2.3.3, Theorem 7
  (`Heat-Cauchy-Uniqueness`).
-/

open Set Filter Topology InnerProductSpace Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

section SecondFDerivHelpers

private theorem fderiv_fderiv_const_mul {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) (c : ℝ) (x ξ η : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun z => c * g z)) x ξ η = c * fderiv ℝ (fderiv ℝ g) x ξ η := by
  have hfd1 : fderiv ℝ (fun z => c * g z) = fun z => c • fderiv ℝ g z := by
    ext z v
    rw [fderiv_const_mul (hg.differentiable (by simp) z)]
  have dg2 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.contDiffAt.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have h2 : HasFDerivAt (fun z => c • fderiv ℝ g z) (c • fderiv ℝ (fderiv ℝ g) x) x :=
    dg2.hasFDerivAt.const_smul c
  rw [hfd1, h2.fderiv, smul_apply, smul_apply, smul_eq_mul]

private theorem fderiv_fderiv_sub_apply {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x ξ η : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun z => f z - g z)) x ξ η =
      fderiv ℝ (fderiv ℝ f) x ξ η - fderiv ℝ (fderiv ℝ g) x ξ η := by
  have hfd1 : fderiv ℝ (fun z => f z - g z) = fun z => fderiv ℝ f z - fderiv ℝ g z := by
    ext z v
    rw [fderiv_fun_sub (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  have df2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.contDiffAt.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have dg2 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.contDiffAt.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have h2 : HasFDerivAt (fun z => fderiv ℝ f z - fderiv ℝ g z)
      (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x) x :=
    df2.hasFDerivAt.sub dg2.hasFDerivAt
  rw [hfd1, h2.fderiv]
  rfl

end SecondFDerivHelpers

section Barrier

private def gaussExp {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (c * ‖x - y‖ ^ 2)

private theorem contDiff_gaussExp {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {k : WithTop ℕ∞} : ContDiff ℝ k (gaussExp y c) :=
  Real.contDiff_exp.comp (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))

private theorem hasFDerivAt_gaussExp {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (gaussExp y c) ((2 * c * gaussExp y c x) • innerSL ℝ (x - y)) x := by
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z - y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).sub_const y
  have hnsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => ‖z - y‖ ^ 2)
      (2 • innerSL ℝ (x - y)) x := by
    simpa using hsub.norm_sq
  have hcmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => c * ‖z - y‖ ^ 2)
      ((2 * c) • innerSL ℝ (x - y)) x :=
    (hnsq.const_mul c).congr_fderiv (by
      ext v
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring)
  exact ((Real.hasDerivAt_exp (c * ‖x - y‖ ^ 2)).comp_hasFDerivAt x hcmul).congr_fderiv (by
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, gaussExp]
    ring)

private theorem fderiv_gaussExp_apply {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x ξ : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (gaussExp y c) x ξ = 2 * c * gaussExp y c x * ⟪x - y, ξ⟫ := by
  rw [(hasFDerivAt_gaussExp y c x).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]

private theorem fderiv_fderiv_gaussExp_apply {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x ξ η : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (gaussExp y c)) x ξ η =
      4 * c ^ 2 * gaussExp y c x * ⟪x - y, ξ⟫ * ⟪x - y, η⟫ +
        2 * c * gaussExp y c x * ⟪ξ, η⟫ := by
  have hf : fderiv ℝ (gaussExp y c) =
      fun z => (2 * c * gaussExp y c z) • innerSL ℝ (z - y) :=
    funext fun z => (hasFDerivAt_gaussExp y c z).fderiv
  have h1 : HasFDerivAt (fun z => 2 * c * gaussExp y c z)
      ((2 * c) • ((2 * c * gaussExp y c x) • innerSL ℝ (x - y))) x :=
    (hasFDerivAt_gaussExp y c x).const_mul (2 * c)
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => innerSL ℝ (z - y))
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.hasFDerivAt.comp
      x ((hasFDerivAt_id x).sub_const y)
  have hsmul : HasFDerivAt (fun z => (2 * c * gaussExp y c z) • innerSL ℝ (z - y)) _ x :=
    h1.smul h2
  rw [hf, hsmul.fderiv]
  simp [inner_sub_left]
  ring

private theorem sum_fderiv_fderiv_gaussExp {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n,
        fderiv ℝ (fderiv ℝ (gaussExp y c)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1)) =
      (4 * c ^ 2 * ‖x - y‖ ^ 2 + 2 * c * (n : ℝ)) * gaussExp y c x := by
  have hnorm : ∑ i : Fin n, ((x - y) i) ^ 2 = ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hterm : ∀ i : Fin n,
      fderiv ℝ (fderiv ℝ (gaussExp y c)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) =
      4 * c ^ 2 * gaussExp y c x * ((x - y) i) ^ 2 + 2 * c * gaussExp y c x := by
    intro i
    have hi1 : ⟪x - y, EuclideanSpace.single i (1 : ℝ)⟫ = (x - y) i := by
      simp [EuclideanSpace.inner_single_right]
    have hi2 : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i 1⟫ = 1 := by
      simp
    rw [fderiv_fderiv_gaussExp_apply, hi1, hi2]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hnorm, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The backwards-shifted Gaussian barrier `(τ₀ - t)^(-n/2) exp(‖x - y‖² / (4 (τ₀ - t)))` used in
the proof of the Cauchy maximum principle on `t < τ₀`. -/
private def tychonoffBarrier {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (τ₀ : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  (τ₀ - p.2) ^ (-(n : ℝ) / 2) * gaussExp y (1 / (4 * (τ₀ - p.2))) p.1

private theorem tychonoffBarrier_pos {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {τ₀ : ℝ}
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (ht : p.2 < τ₀) :
    0 < tychonoffBarrier y τ₀ p :=
  mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht) _) (Real.exp_pos _)

private theorem contDiffAt_tychonoffBarrier {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {τ₀ : ℝ}
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (ht : p.2 < τ₀) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (tychonoffBarrier y τ₀) p := by
  have hτ : τ₀ - p.2 ≠ 0 := (sub_pos.mpr ht).ne'
  have hsub : ContDiffAt ℝ k (fun q : EuclideanSpace ℝ (Fin n) × ℝ => τ₀ - q.2) p :=
    contDiffAt_const.sub contDiffAt_snd
  have hrpow : ContDiffAt ℝ k
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ => (τ₀ - q.2) ^ (-(n : ℝ) / 2)) p :=
    hsub.rpow contDiffAt_const hτ
  have hnsq : ContDiffAt ℝ k (fun q : EuclideanSpace ℝ (Fin n) × ℝ => ‖q.1 - y‖ ^ 2) p :=
    (contDiffAt_fst.sub contDiffAt_const).norm_sq ℝ
  have hden : ContDiffAt ℝ k (fun q : EuclideanSpace ℝ (Fin n) × ℝ => 4 * (τ₀ - q.2)) p :=
    contDiffAt_const.mul hsub
  have hexp : ContDiffAt ℝ k
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
        Real.exp ((1 / (4 * (τ₀ - q.2))) * ‖q.1 - y‖ ^ 2)) p :=
    (contDiffAt_const.div hden (mul_ne_zero four_ne_zero hτ) |>.mul hnsq).exp
  exact hrpow.mul hexp

private theorem contDiff_tychonoffBarrier_x {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (τ₀ t : ℝ)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x => tychonoffBarrier y τ₀ (x, t)) := by
  change ContDiff ℝ k (fun x => (τ₀ - t) ^ (-(n : ℝ) / 2) * gaussExp y (1 / (4 * (τ₀ - t))) x)
  exact contDiff_const.mul (contDiff_gaussExp y _)

private theorem contDiffOn_tychonoffBarrier_t {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    {τ₀ T : ℝ} (hTτ : T < τ₀) (x : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ 1 (fun t => tychonoffBarrier y τ₀ (x, t)) (Ioc 0 T) := by
  intro t ht
  have hAt : ContDiffAt ℝ 1 (tychonoffBarrier y τ₀) (x, t) :=
    contDiffAt_tychonoffBarrier y (ht.2.trans_lt hTτ)
  exact (hAt.comp t (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt

private theorem hasDerivAt_tychonoffBarrier_t {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {τ₀ : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t < τ₀) :
    HasDerivAt (fun s => tychonoffBarrier y τ₀ (x, s))
      (((n : ℝ) / (2 * (τ₀ - t)) + ‖x - y‖ ^ 2 / (4 * (τ₀ - t) ^ 2)) *
        tychonoffBarrier y τ₀ (x, t)) t := by
  set τ := τ₀ - t
  have hτ : 0 < τ := sub_pos.mpr ht
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hsub : HasDerivAt (fun s => τ₀ - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub τ₀
  have hrpow : HasDerivAt (fun s => (τ₀ - s) ^ (-(n : ℝ) / 2))
      ((-(n : ℝ) / 2) * τ ^ (-(n : ℝ) / 2 - 1) * (-1)) t := by
    have h := (hsub.hasFDerivAt.rpow_const (p := -(n : ℝ) / 2) (Or.inl hτ_ne)).hasDerivAt
    exact h.congr_deriv (by simp [τ])
  have hden : HasDerivAt (fun s => 4 * (τ₀ - s)) (-4) t := by
    convert hsub.const_mul 4 using 1
    ring
  have hinv : HasDerivAt (fun s => 1 / (4 * (τ₀ - s))) (1 / (4 * τ ^ 2)) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).div hden (mul_ne_zero four_ne_zero hτ_ne)
    exact h.congr_deriv (by field_simp [hτ_ne]; dsimp only [τ]; ring)
  have harg : HasDerivAt (fun s => (1 / (4 * (τ₀ - s))) * ‖x - y‖ ^ 2)
      (‖x - y‖ ^ 2 / (4 * τ ^ 2)) t := by
    convert hinv.mul_const (‖x - y‖ ^ 2) using 1
    ring
  have hexp : HasDerivAt (fun s => gaussExp y (1 / (4 * (τ₀ - s))) x)
      (gaussExp y (1 / (4 * τ)) x * (‖x - y‖ ^ 2 / (4 * τ ^ 2))) t :=
    (Real.hasDerivAt_exp ((1 / (4 * τ)) * ‖x - y‖ ^ 2)).comp t harg
  have hprod := hrpow.mul hexp
  refine hprod.congr_deriv ?_
  have hrsub : τ ^ (-(n : ℝ) / 2 - 1) = τ ^ (-(n : ℝ) / 2) / τ :=
    Real.rpow_sub_one hτ_ne (-(n : ℝ) / 2)
  rw [hrsub]
  change (-(n : ℝ) / 2) * (τ ^ (-(n : ℝ) / 2) / τ) * (-1) * gaussExp y (1 / (4 * τ)) x +
      τ ^ (-(n : ℝ) / 2) * (gaussExp y (1 / (4 * τ)) x * (‖x - y‖ ^ 2 / (4 * τ ^ 2))) =
    ((n : ℝ) / (2 * τ) + ‖x - y‖ ^ 2 / (4 * τ ^ 2)) *
      (τ ^ (-(n : ℝ) / 2) * gaussExp y (1 / (4 * τ)) x)
  field_simp [hτ_ne]

private theorem tychonoffBarrier_heat_eq {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {τ₀ T : ℝ}
    (hTτ : T < τ₀) {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p.2 ∈ Ioc (0 : ℝ) T) :
    derivWithin (fun s => tychonoffBarrier y τ₀ (p.1, s)) (Ioc 0 T) p.2 -
      ∑ i : Fin n,
        fderiv ℝ (fderiv ℝ (fun z => tychonoffBarrier y τ₀ (z, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 := by
  have ht : p.2 < τ₀ := hp.2.trans_lt hTτ
  set τ := τ₀ - p.2
  have hτ : 0 < τ := sub_pos.mpr ht
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hdt : derivWithin (fun s => tychonoffBarrier y τ₀ (p.1, s)) (Ioc 0 T) p.2 =
      ((n : ℝ) / (2 * τ) + ‖p.1 - y‖ ^ 2 / (4 * τ ^ 2)) * tychonoffBarrier y τ₀ p := by
    have hd := (hasDerivAt_tychonoffBarrier_t y p.1 ht).hasDerivWithinAt (s := Ioc 0 T)
    exact hd.derivWithin (uniqueDiffOn_Ioc 0 T p.2 hp)
  have hdx : (∑ i : Fin n,
        fderiv ℝ (fderiv ℝ (fun z => tychonoffBarrier y τ₀ (z, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
      ((n : ℝ) / (2 * τ) + ‖p.1 - y‖ ^ 2 / (4 * τ ^ 2)) * tychonoffBarrier y τ₀ p := by
    have hfd2 : ∀ i : Fin n,
        fderiv ℝ (fderiv ℝ (fun z => tychonoffBarrier y τ₀ (z, p.2))) p.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
          τ ^ (-(n : ℝ) / 2) *
            fderiv ℝ (fderiv ℝ (gaussExp y (1 / (4 * τ)))) p.1
              (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := fun i =>
      fderiv_fderiv_const_mul (contDiff_gaussExp y (1 / (4 * τ))) (τ ^ (-(n : ℝ) / 2)) p.1 _ _
    simp_rw [hfd2, ← Finset.mul_sum, sum_fderiv_fderiv_gaussExp]
    change τ ^ (-(n : ℝ) / 2) *
        ((4 * (1 / (4 * τ)) ^ 2 * ‖p.1 - y‖ ^ 2 + 2 * (1 / (4 * τ)) * (n : ℝ)) *
          gaussExp y (1 / (4 * τ)) p.1) =
      ((n : ℝ) / (2 * τ) + ‖p.1 - y‖ ^ 2 / (4 * τ ^ 2)) *
        (τ ^ (-(n : ℝ) / 2) * gaussExp y (1 / (4 * τ)) p.1)
    field_simp [hτ_ne]
    ring
  rw [hdt, hdx, sub_self]

private theorem continuousOn_tychonoffBarrier_fderiv {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    {τ₀ T : ℝ} (hTτ : T < τ₀) (i : Fin n) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        fderiv ℝ (fun z => tychonoffBarrier y τ₀ (z, p.2)) p.1 (EuclideanSpace.single i 1))
      (Set.univ ×ˢ Ioc 0 T) := by
  have heq : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      fderiv ℝ (fun z => tychonoffBarrier y τ₀ (z, p.2)) p.1 (EuclideanSpace.single i 1) =
        (τ₀ - p.2) ^ (-(n : ℝ) / 2) *
          (2 * (1 / (4 * (τ₀ - p.2))) * gaussExp y (1 / (4 * (τ₀ - p.2))) p.1 *
            ⟪p.1 - y, EuclideanSpace.single i 1⟫) := by
    intro p
    have hd : DifferentiableAt ℝ (gaussExp y (1 / (4 * (τ₀ - p.2)))) p.1 :=
      (contDiff_gaussExp y _ (k := 1)).differentiable one_ne_zero p.1
    change fderiv ℝ (fun z => (τ₀ - p.2) ^ (-(n : ℝ) / 2) * gaussExp y (1 / (4 * (τ₀ - p.2))) z)
        p.1 (EuclideanSpace.single i 1) = _
    rw [fderiv_const_mul hd, smul_apply, smul_eq_mul, fderiv_gaussExp_apply]
  simp_rw [heq]
  intro p hp
  have ht : p.2 < τ₀ := hp.2.2.trans_lt hTτ
  have hτ_ne : τ₀ - p.2 ≠ 0 := (sub_pos.mpr ht).ne'
  have hc_bar : ContinuousAt (tychonoffBarrier y τ₀) p :=
    (contDiffAt_tychonoffBarrier y ht (k := 1)).continuousAt
  have hc_sub : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ => 4 * (τ₀ - q.2)) p :=
    continuousAt_const.mul (continuousAt_const.sub continuousAt_snd)
  have hc_inv : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ => 2 * (1 / (4 * (τ₀ - q.2))))
      p :=
    continuousAt_const.mul (continuousAt_const.div hc_sub (mul_ne_zero four_ne_zero hτ_ne))
  have hc_inn : ContinuousAt
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ => ⟪q.1 - y, EuclideanSpace.single i 1⟫) p :=
    (continuousAt_fst.sub continuousAt_const).inner continuousAt_const
  have hrew : (fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
        (τ₀ - q.2) ^ (-(n : ℝ) / 2) *
          (2 * (1 / (4 * (τ₀ - q.2))) * gaussExp y (1 / (4 * (τ₀ - q.2))) q.1 *
            ⟪q.1 - y, EuclideanSpace.single i 1⟫)) =
      fun q => tychonoffBarrier y τ₀ q * (2 * (1 / (4 * (τ₀ - q.2)))) *
        ⟪q.1 - y, EuclideanSpace.single i 1⟫ := by
    ext q
    unfold tychonoffBarrier
    ring
  rw [hrew]
  exact ((hc_bar.mul hc_inv).mul hc_inn).continuousWithinAt

private theorem continuousOn_tychonoffBarrier_fderiv2 {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    {τ₀ T : ℝ} (hTτ : T < τ₀) (i j : Fin n) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        fderiv ℝ (fderiv ℝ (fun z => tychonoffBarrier y τ₀ (z, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (Set.univ ×ˢ Ioc 0 T) := by
  have heq : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      fderiv ℝ (fderiv ℝ (fun z => tychonoffBarrier y τ₀ (z, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        tychonoffBarrier y τ₀ p *
          (4 * (1 / (4 * (τ₀ - p.2))) ^ 2 *
              ⟪p.1 - y, EuclideanSpace.single i 1⟫ * ⟪p.1 - y, EuclideanSpace.single j 1⟫ +
            2 * (1 / (4 * (τ₀ - p.2))) *
              ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1⟫) := by
    intro p
    have hfd2 := fderiv_fderiv_const_mul (contDiff_gaussExp y (1 / (4 * (τ₀ - p.2))))
      ((τ₀ - p.2) ^ (-(n : ℝ) / 2)) p.1 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    change fderiv ℝ (fderiv ℝ (fun z =>
        (τ₀ - p.2) ^ (-(n : ℝ) / 2) * gaussExp y (1 / (4 * (τ₀ - p.2))) z)) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
    rw [hfd2, fderiv_fderiv_gaussExp_apply]
    unfold tychonoffBarrier
    ring
  simp_rw [heq]
  intro p hp
  have ht : p.2 < τ₀ := hp.2.2.trans_lt hTτ
  have hτ_ne : τ₀ - p.2 ≠ 0 := (sub_pos.mpr ht).ne'
  have hc_bar : ContinuousAt (tychonoffBarrier y τ₀) p :=
    (contDiffAt_tychonoffBarrier y ht (k := 1)).continuousAt
  have hc_c : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ => 1 / (4 * (τ₀ - q.2))) p :=
    continuousAt_const.div
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_snd))
      (mul_ne_zero four_ne_zero hτ_ne)
  have hc_i : ContinuousAt
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ => ⟪q.1 - y, EuclideanSpace.single i 1⟫) p :=
    (continuousAt_fst.sub continuousAt_const).inner continuousAt_const
  have hc_j : ContinuousAt
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ => ⟪q.1 - y, EuclideanSpace.single j 1⟫) p :=
    (continuousAt_fst.sub continuousAt_const).inner continuousAt_const
  exact (hc_bar.mul (((((continuousAt_const.mul (hc_c.pow 2)).mul hc_i).mul hc_j).add
    ((continuousAt_const.mul hc_c).mul continuousAt_const)))).continuousWithinAt

private theorem continuousOn_tychonoffBarrier_deriv_t {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    {τ₀ T : ℝ} (hTτ : T < τ₀) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        derivWithin (fun s => tychonoffBarrier y τ₀ (p.1, s)) (Ioc 0 T) p.2)
      (Set.univ ×ˢ Ioc 0 T) := by
  refine ContinuousOn.congr (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      ((n : ℝ) / (2 * (τ₀ - p.2)) + ‖p.1 - y‖ ^ 2 / (4 * (τ₀ - p.2) ^ 2)) *
        tychonoffBarrier y τ₀ p) ?_ ?_
  · intro p hp
    have ht : p.2 < τ₀ := hp.2.2.trans_lt hTτ
    have hτ_ne : τ₀ - p.2 ≠ 0 := (sub_pos.mpr ht).ne'
    have hc_bar : ContinuousAt (tychonoffBarrier y τ₀) p :=
      (contDiffAt_tychonoffBarrier y ht (k := 1)).continuousAt
    have hc_sub : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ => τ₀ - q.2) p :=
      continuousAt_const.sub continuousAt_snd
    have hc1 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ => (n : ℝ) / (2 * (τ₀ - q.2)))
        p :=
      continuousAt_const.div (continuousAt_const.mul hc_sub) (mul_ne_zero two_ne_zero hτ_ne)
    have hc2 : ContinuousAt
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ => ‖q.1 - y‖ ^ 2 / (4 * (τ₀ - q.2) ^ 2)) p :=
      (((continuousAt_fst.sub continuousAt_const).norm.pow 2)).div
        (continuousAt_const.mul (hc_sub.pow 2))
        (mul_ne_zero four_ne_zero (pow_ne_zero 2 hτ_ne))
    exact ((hc1.add hc2).mul hc_bar).continuousWithinAt
  · intro p hp
    have ht : p.2 < τ₀ := hp.2.2.trans_lt hTτ
    exact ((hasDerivAt_tychonoffBarrier_t y p.1 ht).hasDerivWithinAt (s := Ioc 0 T)).derivWithin
      (uniqueDiffOn_Ioc 0 T p.2 hp.2)

end Barrier

section CauchyMax

private theorem pde_Ioc_of_Ioo {n : ℕ} {T : ℝ} (hT : 0 < T)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (huxx_cont : ∀ i j : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))
        (Set.univ ×ˢ Ioc 0 T))
    (hut_cont :
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2)
        (Set.univ ×ˢ Ioc 0 T))
    (hpde : ∀ p ∈ Set.univ ×ˢ Ioo 0 T,
      deriv (fun s => u (p.1, s)) p.2 -
        ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = 0) :
    ∀ p ∈ Set.univ ×ˢ Ioc 0 T,
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = 0 := by
  let F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p =>
    derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
      ∑ i : Fin n,
        fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1)
  have hF_cont : ContinuousOn F (Set.univ ×ˢ Ioc 0 T) :=
    hut_cont.sub (continuousOn_finsetSum Finset.univ fun i _ => huxx_cont i i)
  have hF_Ioo : ∀ (x : EuclideanSpace ℝ (Fin n)), ∀ s ∈ Ioo (0 : ℝ) T, F (x, s) = 0 := by
    intro x s hs
    have hnhds : Ioc (0 : ℝ) T ∈ 𝓝 s := Ioc_mem_nhds hs.1 hs.2
    have hdw : derivWithin (fun τ => u (x, τ)) (Ioc 0 T) s = deriv (fun τ => u (x, τ)) s :=
      derivWithin_of_mem_nhds hnhds
    simpa [F, hdw] using hpde (x, s) ⟨trivial, hs⟩
  intro p hp
  have hslice : ContinuousOn (fun s => F (p.1, s)) (Ioc 0 T) :=
    hF_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨trivial, hs⟩)
  have ht_cl : p.2 ∈ closure (Ioo (0 : ℝ) T) := by
    rw [closure_Ioo hT.ne]
    exact Ioc_subset_Icc_self hp.2
  have hne : (𝓝[Ioo (0 : ℝ) T] p.2).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht_cl
  have h1 : Tendsto (fun s => F (p.1, s)) (𝓝[Ioo (0 : ℝ) T] p.2) (𝓝 (F p)) :=
    (hslice p.2 hp.2).mono Ioo_subset_Ioc_self
  have h2 : Tendsto (fun s => F (p.1, s)) (𝓝[Ioo (0 : ℝ) T] p.2) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => (hF_Ioo p.1 s hs).symm)
  exact tendsto_nhds_unique h1 h2

private structure IsCauchyC21 {n : ℕ} (T : ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop where
  ux : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x, t))
  ut : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T)
  ux_cont : ∀ i : Fin n, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
    fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) (Set.univ ×ˢ Ioc 0 T)
  uxx_cont : ∀ i j : Fin n, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
    fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)) (Set.univ ×ˢ Ioc 0 T)
  ut_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
    derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2) (Set.univ ×ˢ Ioc 0 T)
  uc : ContinuousOn u (Set.univ ×ˢ Icc 0 T)

/-- Small-time upper bound (`4 a T < 1`): if `u ≤ M` at `t = 0` and `u(x, t) ≤ A exp(a ‖x‖²)`
with `4 a T < 1`, then `u ≤ M` on `ℝⁿ × [0, T]`. -/
private theorem cauchy_upper_bound_small_time {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 < T)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hreg : IsCauchyC21 T u)
    (hpde_Ioc : ∀ p ∈ Set.univ ×ˢ Ioc 0 T,
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) = 0)
    {M : ℝ} (hinit : ∀ x : EuclideanSpace ℝ (Fin n), u (x, 0) ≤ M)
    {A a : ℝ} (hA : 0 < A) (ha : 0 < a) (hsmall : 4 * a * T < 1)
    (hgrowth : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc (0 : ℝ) T,
      u (x, t) ≤ A * Real.exp (a * ‖x‖ ^ 2)) :
    ∀ y : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc (0 : ℝ) T, u (y, t) ≤ M := by
  rcases hreg with ⟨hux, hut, hux_cont, huxx_cont, hut_cont, huc⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, ?_⟩⟩
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, hn⟩) h
    simp at h0
  set τ₀ : ℝ := (T + 1 / (4 * a)) / 2
  have ha4_pos : 0 < 4 * a := by positivity
  have hT_lt_inv : T < 1 / (4 * a) := by
    rw [lt_div_iff₀ ha4_pos]
    linarith
  have hTτ : T < τ₀ := by
    change T < (T + 1 / (4 * a)) / 2
    linarith
  have hτ_pos : 0 < τ₀ := hT.trans hTτ
  have h4aτ : 4 * a * τ₀ < 1 := by
    have h1 : τ₀ < 1 / (4 * a) := by
      change (T + 1 / (4 * a)) / 2 < 1 / (4 * a)
      linarith
    have h2 := mul_lt_mul_of_pos_left h1 ha4_pos
    field_simp [ha4_pos.ne'] at h2
    linarith
  set γ : ℝ := 1 / (4 * τ₀) - a
  have hγ : 0 < γ := by
    change 0 < 1 / (4 * τ₀) - a
    rw [sub_pos, lt_div_iff₀ (by positivity)]
    linarith
  intro y t₀ ht₀
  have hbar_pos₀ : 0 < tychonoffBarrier y τ₀ (y, t₀) :=
    tychonoffBarrier_pos y (ht₀.2.trans_lt hTτ)
  refine le_of_forall_pos_le_add fun η hη => ?_
  set μ : ℝ := η / tychonoffBarrier y τ₀ (y, t₀)
  have hμ : 0 < μ := div_pos hη hbar_pos₀
  set c₀ : ℝ := μ * τ₀ ^ (-(n : ℝ) / 2)
  have hc₀ : 0 < c₀ := mul_pos hμ (Real.rpow_pos_of_pos hτ_pos _)
  set C₁ : ℝ := (a + 2 * a ^ 2 / γ) * ‖y‖ ^ 2
  set num : ℝ := 2 * (A * Real.exp C₁ + |M| + 1)
  have hnum : 0 < num := by
    change 0 < 2 * (A * Real.exp C₁ + |M| + 1)
    positivity
  set r : ℝ := Real.sqrt (num / (c₀ * γ))
  have hr_sq_pos : 0 < num / (c₀ * γ) := div_pos hnum (mul_pos hc₀ hγ)
  have hr : 0 < r := Real.sqrt_pos.mpr hr_sq_pos
  have hr_sq : r ^ 2 = num / (c₀ * γ) := Real.sq_sqrt hr_sq_pos.le
  set U : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball y r
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball
  have hU_ne : U.Nonempty := ⟨y, Metric.mem_ball_self hr⟩
  set v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => u p - μ * tychonoffBarrier y τ₀ p
  have hvx : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 2 (fun x => v (x, t)) U := fun t ht =>
    ((hux t ht).sub (contDiff_const.mul (contDiff_tychonoffBarrier_x y τ₀ t))).contDiffOn
  have hvt : ∀ x ∈ U, ContDiffOn ℝ 1 (fun t => v (x, t)) (Ioc 0 T) := fun x _ =>
    (hut x).sub ((contDiffOn_const (c := μ)).mul (contDiffOn_tychonoffBarrier_t y hTτ x))
  have hsub_cyl : U ×ˢ Ioc (0 : ℝ) T ⊆ Set.univ ×ˢ Ioc (0 : ℝ) T :=
    prod_mono (subset_univ _) Subset.rfl
  have hvx_cont : ∀ i : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fun z => v (z, p.2)) p.1 (EuclideanSpace.single i 1))
        (U ×ˢ Ioc 0 T) := by
    intro i
    refine ContinuousOn.congr
      (((hux_cont i).sub ((continuousOn_const (c := μ)).mul
        (continuousOn_tychonoffBarrier_fderiv y hTτ i))).mono hsub_cyl)
      fun p hp => ?_
    have du : DifferentiableAt ℝ (fun z => u (z, p.2)) p.1 :=
      (hux p.2 hp.2).differentiable (by simp) p.1
    have db : DifferentiableAt ℝ (fun z => tychonoffBarrier y τ₀ (z, p.2)) p.1 :=
      (contDiff_tychonoffBarrier_x y τ₀ p.2 (k := 1)).differentiable one_ne_zero p.1
    change fderiv ℝ (fun z => u (z, p.2) - μ * tychonoffBarrier y τ₀ (z, p.2)) p.1
        (EuclideanSpace.single i 1) = _
    rw [fderiv_fun_sub du (db.const_mul μ), fderiv_const_mul db]
    simp
  have hvxx_cont : ∀ i j : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fderiv ℝ (fun z => v (z, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))
        (U ×ˢ Ioc 0 T) := by
    intro i j
    refine ContinuousOn.congr
      (((huxx_cont i j).sub ((continuousOn_const (c := μ)).mul
        (continuousOn_tychonoffBarrier_fderiv2 y hTτ i j))).mono hsub_cyl)
      fun p hp => ?_
    have hu2 : ContDiff ℝ 2 (fun z => u (z, p.2)) := hux p.2 hp.2
    have hb2 : ContDiff ℝ 2 (fun z => tychonoffBarrier y τ₀ (z, p.2)) :=
      contDiff_tychonoffBarrier_x y τ₀ p.2
    change fderiv ℝ (fderiv ℝ (fun z => u (z, p.2) - μ * tychonoffBarrier y τ₀ (z, p.2))) p.1
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
    rw [fderiv_fderiv_sub_apply hu2 (contDiff_const.mul hb2), fderiv_fderiv_const_mul hb2 μ]
    rfl
  have hvt_cont :
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          derivWithin (fun s => v (p.1, s)) (Ioc 0 T) p.2)
        (U ×ˢ Ioc 0 T) := by
    refine ContinuousOn.congr
      ((hut_cont.sub ((continuousOn_const (c := μ)).mul
        (continuousOn_tychonoffBarrier_deriv_t y hTτ))).mono hsub_cyl)
      fun p hp => ?_
    have du : DifferentiableWithinAt ℝ (fun s => u (p.1, s)) (Ioc 0 T) p.2 :=
      (hut p.1).differentiableOn one_ne_zero p.2 hp.2
    have db : DifferentiableWithinAt ℝ (fun s => tychonoffBarrier y τ₀ (p.1, s)) (Ioc 0 T) p.2 :=
      (contDiffOn_tychonoffBarrier_t y hTτ p.1).differentiableOn one_ne_zero p.2 hp.2
    change derivWithin (fun s => u (p.1, s) - μ * tychonoffBarrier y τ₀ (p.1, s)) (Ioc 0 T) p.2 = _
    rw [derivWithin_fun_sub du (db.const_mul μ), derivWithin_const_mul _ db]
    rfl
  have hcl_sub : closure (U ×ˢ Ioc (0 : ℝ) T) ⊆ Set.univ ×ˢ Icc (0 : ℝ) T := by
    rw [closure_prod_eq, closure_Ioc hT.ne]
    exact prod_mono (subset_univ _) Subset.rfl
  have hvc : ContinuousOn v (closure (U ×ˢ Ioc 0 T)) := by
    refine (huc.mono hcl_sub).sub (continuousOn_const.mul ?_)
    intro p hp
    have hpIcc := hcl_sub hp
    exact (contDiffAt_tychonoffBarrier y (hpIcc.2.2.trans_lt hTτ) (k := 1)).continuousAt
      |>.continuousWithinAt
  have hvpde : ∀ p ∈ U ×ˢ Ioc 0 T,
      derivWithin (fun s => v (p.1, s)) (Ioc 0 T) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          (if i = j then (1 : ℝ) else 0) *
            fderiv ℝ (fderiv ℝ (fun z => v (z, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) +
        ∑ i : Fin n,
          (0 : ℝ) * fderiv ℝ (fun z => v (z, p.2)) p.1 (EuclideanSpace.single i 1) ≤ 0 := by
    intro p hp
    have hu2 : ContDiff ℝ 2 (fun z => u (z, p.2)) := hux p.2 hp.2
    have hb2 : ContDiff ℝ 2 (fun z => tychonoffBarrier y τ₀ (z, p.2)) :=
      contDiff_tychonoffBarrier_x y τ₀ p.2
    have hfd2 : ∀ i : Fin n,
        fderiv ℝ (fderiv ℝ (fun z => v (z, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) =
          fderiv ℝ (fderiv ℝ (fun z => u (z, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) -
            μ * fderiv ℝ (fderiv ℝ (fun z => tychonoffBarrier y τ₀ (z, p.2))) p.1
              (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
      intro i
      change fderiv ℝ (fderiv ℝ (fun z => u (z, p.2) - μ * tychonoffBarrier y τ₀ (z, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = _
      rw [fderiv_fderiv_sub_apply hu2 (contDiff_const.mul hb2), fderiv_fderiv_const_mul hb2 μ]
    have du_t : DifferentiableWithinAt ℝ (fun s => u (p.1, s)) (Ioc 0 T) p.2 :=
      (hut p.1).differentiableOn one_ne_zero p.2 hp.2
    have db_t : DifferentiableWithinAt ℝ (fun s => tychonoffBarrier y τ₀ (p.1, s)) (Ioc 0 T) p.2 :=
      (contDiffOn_tychonoffBarrier_t y hTτ p.1).differentiableOn one_ne_zero p.2 hp.2
    have hdt : derivWithin (fun s => v (p.1, s)) (Ioc 0 T) p.2 =
        derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
          μ * derivWithin (fun s => tychonoffBarrier y τ₀ (p.1, s)) (Ioc 0 T) p.2 := by
      change derivWithin (fun s => u (p.1, s) - μ * tychonoffBarrier y τ₀ (p.1, s)) (Ioc 0 T) p.2 =
        _
      rw [derivWithin_fun_sub du_t (db_t.const_mul μ), derivWithin_const_mul _ db_t]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, add_zero]
    rw [hdt]
    simp_rw [hfd2, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hu_eq := sub_eq_zero.mp (hpde_Ioc p ⟨trivial, hp.2⟩)
    have hb_eq := sub_eq_zero.mp (tychonoffBarrier_heat_eq y hTτ hp.2)
    rw [hu_eq, hb_eq]
    linarith
  have hwmp := (weak_maximum_principle hn hU_open hU_bdd hU_ne hT (θ := 1) zero_lt_one
    (a := fun _ i j => if i = j then 1 else 0) (b := fun _ _ => 0)
    (fun _ _ => continuousOn_const) (fun _ => continuousOn_const)
    (fun _ _ i j => by simp [eq_comm])
    (fun _ _ ξ => by simp [sq])
    hvx hvt hvx_cont hvxx_cont hvt_cont hvc).1 hvpde
  obtain ⟨⟨q, hq_mem, hq_max⟩, -⟩ := hwmp
  have hq_le : v q ≤ M := by
    rcases hq_mem with ⟨hq_cl, hq_t0⟩ | ⟨hq_fr, hq_t⟩
    · simp only [mem_singleton_iff] at hq_t0
      have hb_pos : 0 < tychonoffBarrier y τ₀ q := by
        rw [show q = (q.1, 0) from Prod.ext rfl hq_t0]
        exact tychonoffBarrier_pos y hτ_pos
      have hu_le : u q ≤ M := by
        rw [show q = (q.1, 0) from Prod.ext rfl hq_t0]
        exact hinit q.1
      change u q - μ * tychonoffBarrier y τ₀ q ≤ M
      linarith [mul_pos hμ hb_pos]
    · have hfr : frontier U = Metric.sphere y r := frontier_ball y hr.ne'
      rw [hfr, Metric.mem_sphere, dist_eq_norm] at hq_fr
      have hτq_pos : 0 < τ₀ - q.2 := sub_pos.mpr (hq_t.2.trans_lt hTτ)
      have hτq_le : τ₀ - q.2 ≤ τ₀ := by linarith [hq_t.1]
      have hrpow_ge : τ₀ ^ (-(n : ℝ) / 2) ≤ (τ₀ - q.2) ^ (-(n : ℝ) / 2) := by
        have hexp_nonpos : -(n : ℝ) / 2 ≤ 0 := by
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
        exact Real.rpow_le_rpow_of_nonpos hτq_pos hτq_le hexp_nonpos
      have hexp_arg_ge : (a + γ) * r ^ 2 ≤ 1 / (4 * (τ₀ - q.2)) * ‖q.1 - y‖ ^ 2 := by
        rw [hq_fr]
        have haγ : a + γ = 1 / (4 * τ₀) := by
          unfold γ
          ring
        rw [haγ]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg r)
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hbar_ge : c₀ * Real.exp ((a + γ) * r ^ 2) ≤ μ * tychonoffBarrier y τ₀ q := by
        unfold c₀ tychonoffBarrier gaussExp
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hμ.le
        exact mul_le_mul hrpow_ge (Real.exp_le_exp.mpr hexp_arg_ge) (Real.exp_nonneg _)
          (Real.rpow_nonneg hτq_pos.le _)
      have hnorm_q : ‖q.1‖ ≤ r + ‖y‖ := by
        calc ‖q.1‖ = ‖(q.1 - y) + y‖ := by abel_nf
          _ ≤ ‖q.1 - y‖ + ‖y‖ := norm_add_le _ _
          _ = r + ‖y‖ := by rw [hq_fr]
      have hyoung : a * ‖q.1‖ ^ 2 ≤ (a + γ / 2) * r ^ 2 + C₁ := by
        have hsq : ‖q.1‖ ^ 2 ≤ (r + ‖y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_q 2
        have h1 : a * ‖q.1‖ ^ 2 ≤ a * (r + ‖y‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq ha.le
        have hdiff : 0 ≤ (Real.sqrt (γ / 2) * r - a * ‖y‖ / Real.sqrt (γ / 2)) ^ 2 := sq_nonneg _
        have hs_pos : 0 < γ / 2 := by positivity
        have hsqrt_ne : Real.sqrt (γ / 2) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
        have hsqrt_sq : Real.sqrt (γ / 2) ^ 2 = γ / 2 := Real.sq_sqrt hs_pos.le
        have h2 : 2 * a * r * ‖y‖ ≤ (γ / 2) * r ^ 2 + 2 * a ^ 2 / γ * ‖y‖ ^ 2 := by
          have hexpand : (Real.sqrt (γ / 2) * r - a * ‖y‖ / Real.sqrt (γ / 2)) ^ 2 =
              (γ / 2) * r ^ 2 - 2 * a * r * ‖y‖ + 2 * a ^ 2 / γ * ‖y‖ ^ 2 := by
            calc (Real.sqrt (γ / 2) * r - a * ‖y‖ / Real.sqrt (γ / 2)) ^ 2
                = Real.sqrt (γ / 2) ^ 2 * r ^ 2 -
                    2 * (Real.sqrt (γ / 2) * (a * ‖y‖ / Real.sqrt (γ / 2))) * r +
                    a ^ 2 * ‖y‖ ^ 2 / Real.sqrt (γ / 2) ^ 2 := by ring
              _ = (γ / 2) * r ^ 2 - 2 * (a * ‖y‖) * r + a ^ 2 * ‖y‖ ^ 2 / (γ / 2) := by
                    rw [hsqrt_sq, mul_div_cancel₀ _ hsqrt_ne]
              _ = (γ / 2) * r ^ 2 - 2 * a * r * ‖y‖ + 2 * a ^ 2 / γ * ‖y‖ ^ 2 := by
                    field_simp [hγ.ne']
          linarith
        unfold C₁
        nlinarith
      have hu_q : u q ≤ A * Real.exp ((a + γ / 2) * r ^ 2 + C₁) := by
        have hg := hgrowth q.1 q.2 hq_t
        exact hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hyoung) hA.le)
      have hexp1 : 1 ≤ Real.exp ((a + γ / 2) * r ^ 2) :=
        Real.one_le_exp (by positivity)
      have hexp_dom : A * Real.exp C₁ + |M| ≤ c₀ * Real.exp ((γ / 2) * r ^ 2) := by
        have hlin : (γ / 2) * r ^ 2 ≤ Real.exp ((γ / 2) * r ^ 2) :=
          (lt_add_one _).le.trans (Real.add_one_le_exp _)
        have hmul : c₀ * ((γ / 2) * r ^ 2) ≤ c₀ * Real.exp ((γ / 2) * r ^ 2) :=
          mul_le_mul_of_nonneg_left hlin hc₀.le
        have heval : c₀ * ((γ / 2) * r ^ 2) = A * Real.exp C₁ + |M| + 1 := by
          rw [hr_sq]
          unfold num
          have hne : c₀ * γ ≠ 0 := (mul_pos hc₀ hγ).ne'
          field_simp [hne]
        linarith
      have hdom : A * Real.exp ((a + γ / 2) * r ^ 2 + C₁) -
          c₀ * Real.exp ((a + γ) * r ^ 2) ≤ M := by
        have hsplit1 : A * Real.exp ((a + γ / 2) * r ^ 2 + C₁) =
            A * Real.exp C₁ * Real.exp ((a + γ / 2) * r ^ 2) := by
          rw [Real.exp_add]
          ring
        have hsplit2 : c₀ * Real.exp ((a + γ) * r ^ 2) =
            c₀ * Real.exp ((γ / 2) * r ^ 2) * Real.exp ((a + γ / 2) * r ^ 2) := by
          rw [show (a + γ) * r ^ 2 = (γ / 2) * r ^ 2 + (a + γ / 2) * r ^ 2 by ring, Real.exp_add]
          ring
        have hM_le : -M ≤ |M| * Real.exp ((a + γ / 2) * r ^ 2) := by
          calc -M ≤ |M| * 1 := by simpa using neg_le_abs M
            _ ≤ |M| * Real.exp ((a + γ / 2) * r ^ 2) :=
              mul_le_mul_of_nonneg_left hexp1 (abs_nonneg M)
        have hmul := mul_le_mul_of_nonneg_right hexp_dom (Real.exp_nonneg ((a + γ / 2) * r ^ 2))
        linarith
      change u q - μ * tychonoffBarrier y τ₀ q ≤ M
      linarith
  have hy_mem : (y, t₀) ∈ closure (U ×ˢ Ioc (0 : ℝ) T) := by
    rw [closure_prod_eq, closure_Ioc hT.ne]
    exact ⟨subset_closure (Metric.mem_ball_self hr), ht₀⟩
  have hvy_le : v (y, t₀) ≤ M := (hq_max (y, t₀) hy_mem).trans hq_le
  have hμ_bar : μ * tychonoffBarrier y τ₀ (y, t₀) = η :=
    div_mul_cancel₀ η hbar_pos₀.ne'
  change u (y, t₀) - μ * tychonoffBarrier y τ₀ (y, t₀) ≤ M at hvy_le
  linarith

/-- General-time upper bound (`T > 0` arbitrary), proved by partitioning `[0, T]` into `N` equal
steps of length `δ = T / N` with `4 a δ < 1` and applying `cauchy_upper_bound_small_time` on each
step. -/
private theorem cauchy_upper_bound {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 < T)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hreg : IsCauchyC21 T u)
    (hpde : ∀ p ∈ Set.univ ×ˢ Ioo 0 T,
      deriv (fun s => u (p.1, s)) p.2 -
        ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) = 0)
    {M : ℝ} (hinit : ∀ x : EuclideanSpace ℝ (Fin n), u (x, 0) ≤ M)
    {A a : ℝ} (hA : 0 < A) (ha : 0 < a)
    (hgrowth : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc (0 : ℝ) T,
      u (x, t) ≤ A * Real.exp (a * ‖x‖ ^ 2)) :
    ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc (0 : ℝ) T, u (x, t) ≤ M := by
  rcases hreg with ⟨hux, hut, hux_cont, huxx_cont, hut_cont, huc⟩
  have hpde_Ioc := pde_Ioc_of_Ioo hT huxx_cont hut_cont hpde
  set N : ℕ := Nat.floor (4 * a * T) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_cast_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have h4aT_lt : 4 * a * T < (N : ℝ) := by
    simpa [N] using Nat.lt_floor_add_one (4 * a * T)
  set δ : ℝ := T / N
  have hδ : 0 < δ := div_pos hT hN_cast_pos
  have hsmall : 4 * a * δ < 1 := by
    change 4 * a * (T / N) < 1
    rw [show 4 * a * (T / (N : ℝ)) = 4 * a * T / N by ring, div_lt_one hN_cast_pos]
    exact h4aT_lt
  have hstep : ∀ k : ℕ, k ≤ N →
      ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc (0 : ℝ) ((k : ℝ) * δ), u (x, t) ≤ M := by
    intro k
    induction k with
    | zero =>
      intro _ x t ht
      simp only [Nat.cast_zero, zero_mul, Icc_self, mem_singleton_iff] at ht
      subst ht
      exact hinit x
    | succ k ih =>
      intro hk1
      have hk : k ≤ N := Nat.le_of_succ_le hk1
      have ihk := ih hk
      set t₀ : ℝ := (k : ℝ) * δ
      have ht₀_nonneg : 0 ≤ t₀ := by positivity
      have ht₀δ_le : t₀ + δ ≤ T := by
        have hcast : ((k : ℝ) + 1) * δ ≤ (N : ℝ) * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ.le
          exact_mod_cast hk1
        have hNδ : (N : ℝ) * δ = T := mul_div_cancel₀ T hN_cast_pos.ne'
        linarith
      set uk : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => u (p.1, t₀ + p.2)
      have hmap_Ioc : MapsTo (fun p : EuclideanSpace ℝ (Fin n) × ℝ => (p.1, t₀ + p.2))
          (Set.univ ×ˢ Ioc 0 δ) (Set.univ ×ˢ Ioc 0 T) := by
        intro p hp
        exact ⟨trivial, by linarith [hp.2.1], by linarith [hp.2.2]⟩
      have hmap_Icc : MapsTo (fun p : EuclideanSpace ℝ (Fin n) × ℝ => (p.1, t₀ + p.2))
          (Set.univ ×ˢ Icc 0 δ) (Set.univ ×ˢ Icc 0 T) := by
        intro p hp
        exact ⟨trivial, by linarith [hp.2.1], by linarith [hp.2.2]⟩
      have hshift_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ => (p.1, t₀ + p.2)) :=
        continuous_fst.prodMk (continuous_const.add continuous_snd)
      have huk_x : ∀ s ∈ Ioc 0 δ, ContDiff ℝ 2 (fun x => uk (x, s)) := fun s hs =>
        hux (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have huk_t : ∀ x : EuclideanSpace ℝ (Fin n),
          ContDiffOn ℝ 1 (fun s => uk (x, s)) (Ioc 0 δ) := fun x =>
        (hut x).comp (contDiff_const.add contDiff_id).contDiffOn
          (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have huk_x_cont : ∀ i : Fin n,
          ContinuousOn
            (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
              fderiv ℝ (fun y => uk (y, p.2)) p.1 (EuclideanSpace.single i 1))
            (Set.univ ×ˢ Ioc 0 δ) := fun i =>
        (hux_cont i).comp hshift_cont.continuousOn hmap_Ioc
      have huk_xx_cont : ∀ i j : Fin n,
          ContinuousOn
            (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
              fderiv ℝ (fderiv ℝ (fun y => uk (y, p.2))) p.1 (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1))
            (Set.univ ×ˢ Ioc 0 δ) := fun i j =>
        (huxx_cont i j).comp hshift_cont.continuousOn hmap_Ioc
      have hdw_shift : ∀ (x : EuclideanSpace ℝ (Fin n)), ∀ s ∈ Ioc (0 : ℝ) δ,
          derivWithin (fun τ => uk (x, τ)) (Ioc 0 δ) s =
            derivWithin (fun τ => u (x, τ)) (Ioc 0 T) (t₀ + s) := by
        intro x s hs
        have hsT : t₀ + s ∈ Ioc (0 : ℝ) T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hdu : HasDerivWithinAt (fun τ => u (x, τ))
            (derivWithin (fun τ => u (x, τ)) (Ioc 0 T) (t₀ + s)) (Ioc 0 T) (t₀ + s) :=
          ((hut x).differentiableOn one_ne_zero (t₀ + s) hsT).hasDerivWithinAt
        have hds : HasDerivWithinAt (fun τ => t₀ + τ) 1 (Ioc 0 δ) s := by
          simpa using (hasDerivWithinAt_id s (Ioc 0 δ)).const_add t₀
        have hcomp : HasDerivWithinAt (fun τ => uk (x, τ))
            (derivWithin (fun τ => u (x, τ)) (Ioc 0 T) (t₀ + s) * 1) (Ioc 0 δ) s :=
          hdu.comp s hds (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
        simpa using hcomp.derivWithin (uniqueDiffOn_Ioc 0 δ s hs)
      have huk_t_cont :
          ContinuousOn
            (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
              derivWithin (fun s => uk (p.1, s)) (Ioc 0 δ) p.2)
            (Set.univ ×ˢ Ioc 0 δ) :=
        (hut_cont.comp hshift_cont.continuousOn hmap_Ioc).congr fun p hp =>
          hdw_shift p.1 p.2 hp.2
      have huk_c : ContinuousOn uk (Set.univ ×ˢ Icc 0 δ) :=
        huc.comp hshift_cont.continuousOn hmap_Icc
      have huk_pde : ∀ p ∈ Set.univ ×ˢ Ioc 0 δ,
          derivWithin (fun s => uk (p.1, s)) (Ioc 0 δ) p.2 -
            ∑ i : Fin n,
              fderiv ℝ (fderiv ℝ (fun y => uk (y, p.2))) p.1 (EuclideanSpace.single i 1)
                (EuclideanSpace.single i 1) = 0 := by
        intro p hp
        rw [hdw_shift p.1 p.2 hp.2]
        exact hpde_Ioc (p.1, t₀ + p.2) (hmap_Ioc hp)
      have huk_init : ∀ x : EuclideanSpace ℝ (Fin n), uk (x, 0) ≤ M := by
        intro x
        change u (x, t₀ + 0) ≤ M
        rw [add_zero]
        exact ihk x t₀ ⟨ht₀_nonneg, le_rfl⟩
      have huk_growth : ∀ x : EuclideanSpace ℝ (Fin n), ∀ s ∈ Icc (0 : ℝ) δ,
          uk (x, s) ≤ A * Real.exp (a * ‖x‖ ^ 2) := fun x s hs =>
        hgrowth x (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsmall_res := cauchy_upper_bound_small_time hn hδ
        ⟨huk_x, huk_t, huk_x_cont, huk_xx_cont, huk_t_cont, huk_c⟩
        huk_pde huk_init hA ha hsmall huk_growth
      intro x t ht
      by_cases hle : t ≤ t₀
      · exact ihk x t ⟨ht.1, hle⟩
      · push Not at hle
        have hs : t - t₀ ∈ Icc (0 : ℝ) δ := by
          refine ⟨by linarith, ?_⟩
          have : ((k + 1 : ℕ) : ℝ) * δ = t₀ + δ := by
            push_cast
            ring
          linarith [ht.2]
        have h := hsmall_res x (t - t₀) hs
        simpa [uk, add_sub_cancel] using h
  have hNT := hstep N le_rfl
  have hNδ : (N : ℝ) * δ = T := mul_div_cancel₀ T hN_cast_pos.ne'
  rw [hNδ] at hNT
  exact hNT

/-- **Maximum principle for the Cauchy problem of the heat equation**
(`Heat-Cauchy-Maximum-Principle`,
L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.3.3, Theorem 6, printed pp. 57–58).
Suppose `u ∈ C²₁(ℝⁿ × (0, T]) ∩ C(ℝⁿ × [0, T])` (`n > 0`, `T > 0`) solves `uₜ - Δu = 0` in
`ℝⁿ × (0, T)` with initial data `u(x, 0) = g(x)` on `ℝⁿ`, and satisfies the quadratic exponential
growth bound `u(x, t) ≤ A exp(a ‖x‖²)` on `ℝⁿ × [0, T]` for constants `A, a > 0`. Then
`sup_{ℝⁿ × [0, T]} u = sup_{ℝⁿ} g`.

Because `Real`'s `sSup` is conditionally complete (returning `0` on sets not bounded above, which
would conflate unbounded solutions such as Tychonoff's counterexample when `sup g = 0`), the
extended-real equality `sup_{ℝⁿ × [0, T]} u = sup_{ℝⁿ} g` is stated in `ℝ` as the conjunction of:
1. Every real upper bound `M` of `g` on `ℝⁿ` bounds `u` on `ℝⁿ × [0, T]` (characterizing the upper
   bounds in `ℝ`, since the converse is immediate from `u(x, 0) = g(x)`).
2. `u` is bounded above on `ℝⁿ × [0, T]` if and only if `g` is bounded above on `ℝⁿ` (handling the
   `+∞` case without `sSup` junk values).
3. The conditional supremum identity `sSup (u '' (Set.univ ×ˢ Icc 0 T)) = sSup (Set.range g)`. -/
theorem heat_cauchy_maximum_principle {n : ℕ} (hn : 0 < n)
    {T : ℝ} (hT : 0 < T)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hux : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T))
    (hux_cont : ∀ i : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1))
        (Set.univ ×ˢ Ioc 0 T))
    (huxx_cont : ∀ i j : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))
        (Set.univ ×ˢ Ioc 0 T))
    (hut_cont :
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2)
        (Set.univ ×ˢ Ioc 0 T))
    (huc : ContinuousOn u (Set.univ ×ˢ Icc 0 T))
    (hpde : ∀ p ∈ Set.univ ×ˢ Ioo 0 T,
      deriv (fun s => u (p.1, s)) p.2 -
        ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = 0)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin n), u (x, 0) = g x)
    {A a : ℝ} (hA : 0 < A) (ha : 0 < a)
    (hgrowth : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc (0 : ℝ) T,
      u (x, t) ≤ A * Real.exp (a * ‖x‖ ^ 2)) :
    (∀ M : ℝ, (∀ x : EuclideanSpace ℝ (Fin n), g x ≤ M) →
        ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, u p ≤ M) ∧
      (BddAbove (u '' (Set.univ ×ˢ Icc (0 : ℝ) T)) ↔ BddAbove (Set.range g)) ∧
      sSup (u '' (Set.univ ×ˢ Icc (0 : ℝ) T)) = sSup (Set.range g) := by
  have hub : ∀ M : ℝ, (∀ x : EuclideanSpace ℝ (Fin n), g x ≤ M) →
      ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, u p ≤ M := by
    intro M hgM p hp
    exact cauchy_upper_bound hn hT ⟨hux, hut, hux_cont, huxx_cont, hut_cont, huc⟩ hpde
      (fun x => by rw [hinit x]; exact hgM x) hA ha hgrowth p.1 p.2 hp.2
  have hbdd_iff : BddAbove (u '' (Set.univ ×ˢ Icc (0 : ℝ) T)) ↔ BddAbove (Set.range g) := by
    constructor
    · rintro ⟨M, hM⟩
      refine ⟨M, ?_⟩
      rintro _ ⟨x, rfl⟩
      rw [← hinit x]
      exact hM ⟨(x, 0), ⟨trivial, left_mem_Icc.mpr hT.le⟩, rfl⟩
    · rintro ⟨M, hM⟩
      refine ⟨M, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact hub M (fun x => hM ⟨x, rfl⟩) p hp
  refine ⟨hub, hbdd_iff, ?_⟩
  by_cases hbg : BddAbove (Set.range g)
  · have hbu : BddAbove (u '' (Set.univ ×ˢ Icc (0 : ℝ) T)) := hbdd_iff.mpr hbg
    have hne_g : (Set.range g).Nonempty := Set.range_nonempty g
    have hne_u : (u '' (Set.univ ×ˢ Icc (0 : ℝ) T)).Nonempty :=
      ⟨u (0, 0), (0, 0), ⟨trivial, left_mem_Icc.mpr hT.le⟩, rfl⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le hne_u ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hub (sSup (Set.range g)) (fun x => le_csSup hbg ⟨x, rfl⟩) p hp
    · refine csSup_le hne_g ?_
      rintro _ ⟨x, rfl⟩
      rw [← hinit x]
      exact le_csSup hbu ⟨(x, 0), ⟨trivial, left_mem_Icc.mpr hT.le⟩, rfl⟩
  · have hnbu : ¬ BddAbove (u '' (Set.univ ×ˢ Icc (0 : ℝ) T)) := mt hbdd_iff.mp hbg
    rw [Real.sSup_of_not_bddAbove hnbu, Real.sSup_of_not_bddAbove hbg]

private theorem cauchy_sub_le {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 < T)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {v₁ v₂ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hreg₁ : IsCauchyC21 T v₁) (hreg₂ : IsCauchyC21 T v₂)
    (hp₁ : ∀ p ∈ Set.univ ×ˢ Ioo 0 T,
      deriv (fun s => v₁ (p.1, s)) p.2 -
        ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => v₁ (y, p.2))) p.1 (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) = f p)
    (hp₂ : ∀ p ∈ Set.univ ×ˢ Ioo 0 T,
      deriv (fun s => v₂ (p.1, s)) p.2 -
        ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => v₂ (y, p.2))) p.1 (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) = f p)
    (hi₁ : ∀ x : EuclideanSpace ℝ (Fin n), v₁ (x, 0) = g x)
    (hi₂ : ∀ x : EuclideanSpace ℝ (Fin n), v₂ (x, 0) = g x)
    {A a : ℝ} (hA : 0 < A) (ha : 0 < a)
    (hgr : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc (0 : ℝ) T,
      v₁ (x, t) - v₂ (x, t) ≤ A * Real.exp (a * ‖x‖ ^ 2)) :
    ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, v₁ p ≤ v₂ p := by
  rcases hreg₁ with ⟨hv₁x, hv₁t, hv₁x_c, hv₁xx_c, hv₁t_c, hv₁c⟩
  rcases hreg₂ with ⟨hv₂x, hv₂t, hv₂x_c, hv₂xx_c, hv₂t_c, hv₂c⟩
  set w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => v₁ p - v₂ p
  have hwx : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => w (x, t)) := fun t ht =>
    (hv₁x t ht).sub (hv₂x t ht)
  have hwt : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => w (x, t)) (Ioc 0 T) :=
    fun x => (hv₁t x).sub (hv₂t x)
  have hwx_c : ∀ i : Fin n, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      fderiv ℝ (fun y => w (y, p.2)) p.1 (EuclideanSpace.single i 1)) (Set.univ ×ˢ Ioc 0 T) := by
    intro i
    refine ContinuousOn.congr ((hv₁x_c i).sub (hv₂x_c i)) fun p hp => ?_
    have d1 := (hv₁x p.2 hp.2).differentiable (by simp) p.1
    have d2 := (hv₂x p.2 hp.2).differentiable (by simp) p.1
    change fderiv ℝ (fun y => v₁ (y, p.2) - v₂ (y, p.2)) p.1 (EuclideanSpace.single i 1) = _
    rw [fderiv_fun_sub d1 d2]
    rfl
  have hwxx_c : ∀ i j : Fin n, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      fderiv ℝ (fderiv ℝ (fun y => w (y, p.2))) p.1 (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) (Set.univ ×ˢ Ioc 0 T) := by
    intro i j
    refine ContinuousOn.congr ((hv₁xx_c i j).sub (hv₂xx_c i j)) fun p hp =>
      fderiv_fderiv_sub_apply (hv₁x p.2 hp.2) (hv₂x p.2 hp.2) p.1 _ _
  have hwt_c : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      derivWithin (fun s => w (p.1, s)) (Ioc 0 T) p.2) (Set.univ ×ˢ Ioc 0 T) := by
    refine ContinuousOn.congr (hv₁t_c.sub hv₂t_c) fun p hp => ?_
    have d1 := (hv₁t p.1).differentiableOn one_ne_zero p.2 hp.2
    have d2 := (hv₂t p.1).differentiableOn one_ne_zero p.2 hp.2
    change derivWithin (fun s => v₁ (p.1, s) - v₂ (p.1, s)) (Ioc 0 T) p.2 = _
    exact derivWithin_fun_sub d1 d2
  have hwc : ContinuousOn w (Set.univ ×ˢ Icc 0 T) := hv₁c.sub hv₂c
  have hwpde : ∀ p ∈ Set.univ ×ˢ Ioo 0 T,
      deriv (fun s => w (p.1, s)) p.2 -
        ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => w (y, p.2))) p.1 (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) = 0 := by
    intro p hp
    have hpIoc : p.2 ∈ Ioc 0 T := Ioo_subset_Ioc_self hp.2
    have hnhds : Ioc (0 : ℝ) T ∈ 𝓝 p.2 := Ioc_mem_nhds hp.2.1 hp.2.2
    have dt1 : DifferentiableAt ℝ (fun s => v₁ (p.1, s)) p.2 :=
      ((hv₁t p.1).contDiffAt hnhds).differentiableAt one_ne_zero
    have dt2 : DifferentiableAt ℝ (fun s => v₂ (p.1, s)) p.2 :=
      ((hv₂t p.1).contDiffAt hnhds).differentiableAt one_ne_zero
    have hdt : deriv (fun s => w (p.1, s)) p.2 =
        deriv (fun s => v₁ (p.1, s)) p.2 - deriv (fun s => v₂ (p.1, s)) p.2 := by
      change deriv (fun s => v₁ (p.1, s) - v₂ (p.1, s)) p.2 = _
      exact deriv_sub dt1 dt2
    have hfd2 : ∀ i : Fin n,
        fderiv ℝ (fderiv ℝ (fun y => w (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) =
          fderiv ℝ (fderiv ℝ (fun y => v₁ (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) -
            fderiv ℝ (fderiv ℝ (fun y => v₂ (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) := fun i =>
      fderiv_fderiv_sub_apply (hv₁x p.2 hpIoc) (hv₂x p.2 hpIoc) p.1 _ _
    rw [hdt]
    simp_rw [hfd2, Finset.sum_sub_distrib]
    linarith [hp₁ p hp, hp₂ p hp]
  have hwinit : ∀ x : EuclideanSpace ℝ (Fin n), w (x, 0) = 0 := fun x => by
    simp [w, hi₁ x, hi₂ x]
  have hmax := (heat_cauchy_maximum_principle hn hT (g := fun _ => 0)
    hwx hwt hwx_c hwxx_c hwt_c hwc hwpde hwinit hA ha hgr).1 0 (fun _ => le_rfl)
  exact fun p hp => sub_nonpos.mp (hmax p hp)

/-- **Uniqueness for the Cauchy problem of the heat equation**
(`Heat-Cauchy-Uniqueness`,
L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.3.3, Theorem 7, printed p. 59).
Let `g` be continuous on `ℝⁿ` (`n > 0`) and `f` be continuous on `ℝⁿ × [0, T]` (`T > 0`). Any two
solutions `u₁, u₂ ∈ C²₁(ℝⁿ × (0, T]) ∩ C(ℝⁿ × [0, T])` of `uₜ - Δu = f` in `ℝⁿ × (0, T)` with
`u(x, 0) = g(x)` on `ℝⁿ` that satisfy quadratic exponential growth bounds
`|u₁(x, t)| ≤ A₁ exp(a₁ ‖x‖²)` and `|u₂(x, t)| ≤ A₂ exp(a₂ ‖x‖²)` on `ℝⁿ × [0, T]` for positive
constants `A₁, a₁, A₂, a₂ > 0` agree everywhere on `ℝⁿ × [0, T]`.

Each solution is allowed its own growth constants `(A₁, a₁)` and `(A₂, a₂)` so that uniqueness
holds across the full class of solutions satisfying `|u(x, t)| ≤ A exp(a ‖x‖²)` for some
`A, a > 0`. -/
theorem heat_cauchy_uniqueness {n : ℕ} (hn : 0 < n)
    {T : ℝ} (hT : 0 < T)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f (Set.univ ×ˢ Icc 0 T))
    (hg_cont : Continuous g)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu₁x : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u₁ (x, t)))
    (hu₁t : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => u₁ (x, t)) (Ioc 0 T))
    (hu₁x_cont : ∀ i : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fun y => u₁ (y, p.2)) p.1 (EuclideanSpace.single i 1))
        (Set.univ ×ˢ Ioc 0 T))
    (hu₁xx_cont : ∀ i j : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fderiv ℝ (fun y => u₁ (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))
        (Set.univ ×ˢ Ioc 0 T))
    (hu₁t_cont :
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          derivWithin (fun s => u₁ (p.1, s)) (Ioc 0 T) p.2)
        (Set.univ ×ˢ Ioc 0 T))
    (hu₁c : ContinuousOn u₁ (Set.univ ×ˢ Icc 0 T))
    (hu₂x : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u₂ (x, t)))
    (hu₂t : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 (fun t => u₂ (x, t)) (Ioc 0 T))
    (hu₂x_cont : ∀ i : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fun y => u₂ (y, p.2)) p.1 (EuclideanSpace.single i 1))
        (Set.univ ×ˢ Ioc 0 T))
    (hu₂xx_cont : ∀ i j : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          fderiv ℝ (fderiv ℝ (fun y => u₂ (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))
        (Set.univ ×ˢ Ioc 0 T))
    (hu₂t_cont :
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
          derivWithin (fun s => u₂ (p.1, s)) (Ioc 0 T) p.2)
        (Set.univ ×ˢ Ioc 0 T))
    (hu₂c : ContinuousOn u₂ (Set.univ ×ˢ Icc 0 T))
    (hpde₁ : ∀ p ∈ Set.univ ×ˢ Ioo 0 T,
      deriv (fun s => u₁ (p.1, s)) p.2 -
        ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u₁ (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = f p)
    (hpde₂ : ∀ p ∈ Set.univ ×ˢ Ioo 0 T,
      deriv (fun s => u₂ (p.1, s)) p.2 -
        ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u₂ (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = f p)
    (hinit₁ : ∀ x : EuclideanSpace ℝ (Fin n), u₁ (x, 0) = g x)
    (hinit₂ : ∀ x : EuclideanSpace ℝ (Fin n), u₂ (x, 0) = g x)
    {A₁ a₁ A₂ a₂ : ℝ} (hA₁ : 0 < A₁) (ha₁ : 0 < a₁) (hA₂ : 0 < A₂) (ha₂ : 0 < a₂)
    (hgrowth₁ : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc (0 : ℝ) T,
      |u₁ (x, t)| ≤ A₁ * Real.exp (a₁ * ‖x‖ ^ 2))
    (hgrowth₂ : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc (0 : ℝ) T,
      |u₂ (x, t)| ≤ A₂ * Real.exp (a₂ * ‖x‖ ^ 2)) :
    ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, u₁ p = u₂ p := by
  have _ := hf_cont; have _ := hg_cont; have _ := ha₂
  have hgr_abs : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc (0 : ℝ) T,
      |u₁ (x, t)| + |u₂ (x, t)| ≤ (A₁ + A₂) * Real.exp (max a₁ a₂ * ‖x‖ ^ 2) := by
    intro x t ht
    have he₁ : Real.exp (a₁ * ‖x‖ ^ 2) ≤ Real.exp (max a₁ a₂ * ‖x‖ ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left a₁ a₂) (sq_nonneg _))
    have he₂ : Real.exp (a₂ * ‖x‖ ^ 2) ≤ Real.exp (max a₁ a₂ * ‖x‖ ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right a₁ a₂) (sq_nonneg _))
    have h1 := (hgrowth₁ x t ht).trans (mul_le_mul_of_nonneg_left he₁ hA₁.le)
    have h2 := (hgrowth₂ x t ht).trans (mul_le_mul_of_nonneg_left he₂ hA₂.le)
    linarith
  have hreg₁ : IsCauchyC21 T u₁ := ⟨hu₁x, hu₁t, hu₁x_cont, hu₁xx_cont, hu₁t_cont, hu₁c⟩
  have hreg₂ : IsCauchyC21 T u₂ := ⟨hu₂x, hu₂t, hu₂x_cont, hu₂xx_cont, hu₂t_cont, hu₂c⟩
  have hle₁₂ := cauchy_sub_le hn hT hreg₁ hreg₂ hpde₁ hpde₂ hinit₁ hinit₂
    (add_pos hA₁ hA₂) (lt_max_of_lt_left ha₁)
    fun x t ht => by
      calc u₁ (x, t) - u₂ (x, t) ≤ |u₁ (x, t)| + |u₂ (x, t)| := by
            linarith [le_abs_self (u₁ (x, t)), neg_le_abs (u₂ (x, t))]
        _ ≤ (A₁ + A₂) * Real.exp (max a₁ a₂ * ‖x‖ ^ 2) := hgr_abs x t ht
  have hle₂₁ := cauchy_sub_le hn hT hreg₂ hreg₁ hpde₂ hpde₁ hinit₂ hinit₁
    (add_pos hA₁ hA₂) (lt_max_of_lt_left ha₁)
    fun x t ht => by
      calc u₂ (x, t) - u₁ (x, t) ≤ |u₁ (x, t)| + |u₂ (x, t)| := by
            linarith [neg_le_abs (u₁ (x, t)), le_abs_self (u₂ (x, t))]
        _ ≤ (A₁ + A₂) * Real.exp (max a₁ a₂ * ‖x‖ ^ 2) := hgr_abs x t ht
  exact fun p hp => le_antisymm (hle₁₂ p hp) (hle₂₁ p hp)

end CauchyMax

end PDEBase.Parabolic

end
