/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.QuadraticBarrier
import PDEBase.SecondOrderTest

/-!
# One-sided, two-sided, and comparison bounds for bounded parabolic solutions on ℝⁿ

This module establishes global one-sided and two-sided exponential a priori bounds, together with
whole-space comparison and uniqueness principles, for linear second-order parabolic operators
$$
(P u)(x, t) := \partial_t u(x, t) - \sum_{i,j=1}^n a^{ij}(x, t)\,\partial_{x_i x_j} u(x, t)
  - \sum_{i=1}^n b^i(x, t)\,\partial_{x_i} u(x, t) - c(x, t)\,u(x, t)
$$
on `ℝⁿ × [t₀, t₁]` (`EuclideanSpace ℝ (Fin n) × ℝ`, space-first convention).

## Scope, regularity, and growth

* **Diffusivity and drift:** `a(x, t)` is symmetric and positive semidefinite (degeneracy `a = 0`
  is allowed). No continuity of `a`, `b`, or `c` is required; it suffices that
  `∑ i, a p i i ≤ Λ * (1 + ‖x‖ ^ 2)` (quadratic trace growth, e.g. bounded entries),
  `∑ i, (b p i) ^ 2 ≤ B * (1 + ‖x‖ ^ 2)` (linear drift growth, e.g. bounded entries), and
  `c p ≤ γ`.
* **Solution regularity:** `u` is continuous on the closed slab `ℝⁿ × [t₀, t₁]`, `ContDiff ℝ 2` in
  space at each `t ∈ (t₀, t₁]`, and `DifferentiableOn ℝ (fun s => u (x, s)) (Ioc t₀ t₁)` in time.
  No continuity or boundedness of derivatives of `u` is required.
* **Growth at spatial infinity:** Boundedness of `u` (or subquadratic upper growth
  `∀ ε > 0, ∃ C, u(x, t) ≤ C + ε ‖x‖²`) suffices for the quadratic exponential barrier
  `δ exp (A (t - t₀)) (1 + ‖x‖²)`.

## Main declarations

* `PDEBase.Parabolic.whole_space_parabolic_one_sided_bound_subquadratic` and
  `PDEBase.Parabolic.whole_space_parabolic_one_sided_bound`:
  `P u ≤ K` and `u(·, t₀) ≤ M` (`K, M ≥ 0`, `c ≤ γ`, `γ ≥ 0`) imply
  `u(x, t) ≤ exp (γ (t - t₀)) (M + (t - t₀) K)`.
* `PDEBase.Parabolic.whole_space_parabolic_two_sided_bound_subquadratic`,
  `PDEBase.Parabolic.whole_space_parabolic_two_sided_bound`, and
  `PDEBase.Parabolic.whole_space_parabolic_sSup_bound`: two-sided and supremum bounds.
* `PDEBase.Parabolic.whole_space_parabolic_comparison_subquadratic`,
  `PDEBase.Parabolic.whole_space_parabolic_comparison`,
  `PDEBase.Parabolic.whole_space_parabolic_uniqueness_subquadratic`, and
  `PDEBase.Parabolic.whole_space_parabolic_uniqueness`: comparison and uniqueness.

Sources: `evansPartialDifferentialEquations2010`, §7.1.4, Theorems 8–9 and Remark (pp. 389–391),
and §2.3.3, Theorem 6 (pp. 57–58).
-/

open Set Filter Topology InnerProductSpace Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

/-! ### Private calculus, barrier, and maximum-principle core -/

private theorem nonneg_of_hasDerivWithinAt_Ioc_of_isMaxOn_Ioc {ψ : ℝ → ℝ} {t₀ t₁ s d' : ℝ}
    (hs : s ∈ Ioc t₀ t₁) (hmax : ∀ r ∈ Icc t₀ t₁, ψ r ≤ ψ s)
    (hd : HasDerivWithinAt ψ d' (Ioc t₀ t₁) s) : 0 ≤ d' := by
  have hsub : Ioo t₀ s ⊆ Ioc t₀ t₁ \ {s} := fun r hr =>
    ⟨⟨hr.1, hr.2.le.trans hs.2⟩, ne_of_lt hr.2⟩
  have hIoo_mem : Ioo t₀ s ∈ 𝓝[<] s :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Iio s) (Ioi_mem_nhds hs.1)) fun _ hr =>
      ⟨hr.2, hr.1⟩
  have hle_nhds : 𝓝[<] s ≤ 𝓝[Ioc t₀ t₁ \ {s}] s := by
    rw [nhdsWithin_le_iff]
    exact Filter.mem_of_superset hIoo_mem hsub
  have hslope : Tendsto (slope ψ s) (𝓝[<] s) (𝓝 d') :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left hle_nhds
  refine ge_of_tendsto hslope ?_
  filter_upwards [hIoo_mem] with r hr
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax r ⟨hr.1.le, hr.2.le.trans hs.2⟩))
    (sub_nonpos.mpr hr.2.le)

private theorem fderiv_fderiv_quad_apply₂ {n : ℕ} (κ : ℝ)
    (x u v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => κ * (1 + ‖y‖ ^ 2))) x u v =
      2 * κ * ⟪u, v⟫ := by
  have hf : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => κ * (1 + ‖y‖ ^ 2)) =
      fun z => (2 * κ) • innerSL ℝ z :=
    funext fun z => (hasFDerivAt_quad κ z).fderiv
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => innerSL ℝ z)
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.hasFDerivAt.comp
      x (hasFDerivAt_id x)
  have h3 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => (2 * κ) • innerSL ℝ z)
      ((2 * κ) • ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) x :=
    h2.const_smul (2 * κ)
  rw [hf, h3.fderiv]
  simp

private theorem sum_a_hessian_quad {n : ℕ} (M : Fin n → Fin n → ℝ) (κ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, ∑ j : Fin n,
      M i j *
        fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => κ * (1 + ‖y‖ ^ 2))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      2 * κ * ∑ i : Fin n, M i i := by
  simp only [fderiv_fderiv_quad_apply₂, EuclideanSpace.inner_single_left, map_one,
    PiLp.single_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private theorem sum_a_hessian_le_of_isLocalMax_sub_quad {n : ℕ} {M : Fin n → Fin n → ℝ}
    (hsymm : ∀ i j, M i j = M j i)
    (hpsd : ∀ ξ : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, M i j * ξ i * ξ j)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) {κ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hmax : IsLocalMax (fun y => f y - κ * (1 + ‖y‖ ^ 2)) x₀) :
    ∑ i : Fin n, ∑ j : Fin n,
      M i j * fderiv ℝ (fderiv ℝ f) x₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤
      2 * κ * ∑ i : Fin n, M i i := by
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y => κ * (1 + ‖y‖ ^ 2)
  have hqc : ContDiff ℝ 2 q := contDiff_quad κ
  have hGc : ContDiffAt ℝ 2 (fun y => f y - q y) x₀ := (hf.sub hqc).contDiffAt
  have hL := spatial_operator_nonneg_of_isLocalMax (β := (0 : Fin n → ℝ)) hsymm hpsd hGc hmax
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, neg_nonneg] at hL
  have hsub :
      ∑ i : Fin n, ∑ j : Fin n,
        M i j *
          fderiv ℝ (fderiv ℝ fun y => f y - q y) x₀ (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) =
      (∑ i : Fin n, ∑ j : Fin n,
        M i j *
          fderiv ℝ (fderiv ℝ f) x₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
        2 * κ * ∑ i : Fin n, M i i := by
    rw [← sum_a_hessian_quad M κ x₀, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_fderiv_sub_apply' hf hqc x₀]
    ring
  linarith

private theorem sum_b_fderiv_le_of_isLocalMax_sub_quad {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) {κ : ℝ} (hκ : 0 ≤ κ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hmax : IsLocalMax (fun y => f y - κ * (1 + ‖y‖ ^ 2)) x₀) (β : Fin n → ℝ) :
    ∑ i : Fin n, β i * fderiv ℝ f x₀ (EuclideanSpace.single i 1) ≤
      κ * (∑ i : Fin n, β i ^ 2 + ‖x₀‖ ^ 2) := by
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y => κ * (1 + ‖y‖ ^ 2)
  have hqc : ContDiff ℝ 2 q := contDiff_quad κ
  have hG0 : fderiv ℝ (fun y => f y - q y) x₀ = 0 := hmax.fderiv_eq_zero
  have hfd_sub : fderiv ℝ (fun y => f y - q y) x₀ = fderiv ℝ f x₀ - fderiv ℝ q x₀ :=
    fderiv_sub (hf.differentiable (by simp) x₀) (hqc.differentiable (by simp) x₀)
  have hfd : ∀ v, fderiv ℝ f x₀ v = 2 * κ * ⟪x₀, v⟫ := fun v => by
    have h := congrFun (congrArg DFunLike.coe (hG0.symm.trans hfd_sub)) v
    simp only [zero_apply, sub_apply] at h
    rw [sub_eq_zero.mp h.symm]
    exact fderiv_quad_apply κ x₀ v
  have hnorm_sq : ‖x₀‖ ^ 2 = ∑ i : Fin n, x₀ i ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hsum_bd : ∑ i : Fin n, β i * (2 * x₀ i) ≤ ∑ i : Fin n, (β i ^ 2 + x₀ i ^ 2) :=
    Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (β i - x₀ i)]
  calc
    ∑ i : Fin n, β i * fderiv ℝ f x₀ (EuclideanSpace.single i 1)
        = ∑ i : Fin n, β i * (2 * κ * x₀ i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [hfd, EuclideanSpace.inner_single_right]
    _ = κ * ∑ i : Fin n, β i * (2 * x₀ i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ κ * ∑ i : Fin n, (β i ^ 2 + x₀ i ^ 2) := mul_le_mul_of_nonneg_left hsum_bd hκ
    _ = κ * (∑ i : Fin n, β i ^ 2 + ‖x₀‖ ^ 2) := by
          rw [Finset.sum_add_distrib, hnorm_sq]

/-- Core maximum principle on `ℝⁿ × [t₀, t₁]` for degenerate parabolic operators with quadratic
trace growth on `a`, linear growth on `b`, and subquadratic upper growth on `w`. -/
private theorem core_whole_space_max_subquadratic {n : ℕ} {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ} {Λ B : ℝ}
    (hsymm : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i j : Fin n, a p i j = a p j i)
    (hpsd : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ ξ : Fin n → ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j)
    (ha_tr : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∑ i : Fin n, a p i i ≤ Λ * (1 + ‖p.1‖ ^ 2))
    (hb : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∑ i : Fin n, b p i ^ 2 ≤ B * (1 + ‖p.1‖ ^ 2))
    {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hwx : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (fun x => w (x, t)))
    (hwt : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableOn ℝ (fun s => w (x, s)) (Ioc t₀ t₁))
    (hwc : ContinuousOn w (Set.univ ×ˢ Icc t₀ t₁))
    (hsubquad : ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ p ∈ Set.univ ×ˢ Icc t₀ t₁, w p ≤ C + ε * ‖p.1‖ ^ 2)
    {m : ℝ} (hm : ∀ x : EuclideanSpace ℝ (Fin n), w (x, t₀) ≤ m)
    (hsub : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, m < w p →
      derivWithin (fun s => w (p.1, s)) (Ioc t₀ t₁) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => w (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, b p i * fderiv ℝ (fun y => w (y, p.2)) p.1 (EuclideanSpace.single i 1)) ≤ 0) :
    ∀ p ∈ Set.univ ×ˢ Icc t₀ t₁, w p ≤ m := by
  intro p₁ hp₁
  rcases eq_or_lt_of_le ht₀₁ with rfl | _htlt
  · have ht_eq : p₁.2 = t₀ := le_antisymm hp₁.2.2 hp₁.2.1
    rw [show p₁ = (p₁.1, t₀) from Prod.ext rfl ht_eq]
    exact hm p₁.1
  by_contra hcon
  replace hcon := not_le.mp hcon
  set Λ₀ : ℝ := max Λ 0
  set B₀ : ℝ := max B 0
  set A : ℝ := 2 * Λ₀ + B₀ + 2
  have hA_pos : 1 ≤ A := by
    have h1 : 0 ≤ Λ₀ := le_max_right _ _
    have h2 : 0 ≤ B₀ := le_max_right _ _
    linarith
  let ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q =>
    Real.exp (A * (q.2 - t₀)) * (1 + ‖q.1‖ ^ 2)
  have hψpos : ∀ q, 0 < ψ q := fun q => by positivity
  have hψge : ∀ q ∈ Set.univ ×ˢ Icc t₀ t₁, 1 + ‖q.1‖ ^ 2 ≤ ψ q := fun q hq => by
    have h1 : 1 ≤ Real.exp (A * (q.2 - t₀)) :=
      Real.one_le_exp (mul_nonneg (by linarith) (sub_nonneg.mpr hq.2.1))
    calc
      1 + ‖q.1‖ ^ 2 = 1 * (1 + ‖q.1‖ ^ 2) := by ring
      _ ≤ ψ q := mul_le_mul_of_nonneg_right h1 (by positivity)
  set η : ℝ := w p₁ - m
  have hηpos : 0 < η := sub_pos.mpr hcon
  set δ : ℝ := η / (2 * ψ p₁)
  have hδpos : 0 < δ := div_pos hηpos (by have := hψpos p₁; positivity)
  have hδψ₁ : δ * ψ p₁ = η / 2 := by
    have := (hψpos p₁).ne'
    dsimp [δ]
    field_simp
  obtain ⟨C, hC⟩ := hsubquad (δ / 2) (half_pos hδpos)
  let g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q => w q - δ * ψ q
  have hg₁ : g p₁ = m + η / 2 := by
    change w p₁ - δ * ψ p₁ = m + (w p₁ - m) / 2
    rw [hδψ₁]
    ring
  set R : ℝ := 2 * (|C| + |m| + η) / δ + 1
  have hR_ge : 1 ≤ R := by
    have : 0 ≤ 2 * (|C| + |m| + η) / δ := by positivity
    linarith
  have hout : ∀ q ∈ Set.univ ×ˢ Icc t₀ t₁, R < ‖q.1‖ → g q < g p₁ := fun q hq hqR => by
    have hq_norm_sq : (2 * (|C| + |m| + η) / δ) < ‖q.1‖ ^ 2 := by
      have hq1 : 1 ≤ ‖q.1‖ := le_trans hR_ge hqR.le
      nlinarith
    have hδ_half : |C| + |m| + η < (δ / 2) * ‖q.1‖ ^ 2 := by
      have h := (div_lt_iff₀ (half_pos hδpos)).mp (by
        have hδne := hδpos.ne'
        calc
          (|C| + |m| + η) / (δ / 2) = 2 * (|C| + |m| + η) / δ := by field_simp
          _ < ‖q.1‖ ^ 2 := hq_norm_sq)
      linarith
    have hψq : δ * (1 + ‖q.1‖ ^ 2) ≤ δ * ψ q := mul_le_mul_of_nonneg_left (hψge q hq) hδpos.le
    have hCq := hC q hq
    have hCm := neg_abs_le m
    have hCA := le_abs_self C
    have hCnn := abs_nonneg C
    change g q < g p₁
    rw [hg₁]
    dsimp [g]
    nlinarith
  have hp₁C : p₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc t₀ t₁ := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, hp₁.2⟩
    by_contra hh
    exact lt_irrefl _ (hout p₁ hp₁ (not_le.mp hh))
  have hCc : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc t₀ t₁) :=
    (isCompact_closedBall 0 R).prod isCompact_Icc
  have hψc : Continuous ψ := by
    change Continuous fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
      Real.exp (A * (q.2 - t₀)) * (1 + ‖q.1‖ ^ 2)
    fun_prop
  have hgc : ContinuousOn g (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc t₀ t₁) :=
    (hwc.mono (prod_mono (subset_univ _) subset_rfl)).sub (continuous_const.mul hψc).continuousOn
  obtain ⟨r, hrC, hrmax⟩ := hCc.exists_isMaxOn ⟨p₁, hp₁C⟩ hgc
  have hglob : ∀ q ∈ Set.univ ×ˢ Icc t₀ t₁, g q ≤ g r := fun q hq => by
    by_cases hqR : ‖q.1‖ ≤ R
    · exact hrmax ⟨mem_closedBall_zero_iff.mpr hqR, hq.2⟩
    · exact (hout q hq (not_le.mp hqR)).le.trans (hrmax hp₁C)
  have hgr : m + η / 2 ≤ g r := by
    rw [← hg₁]
    exact hrmax hp₁C
  obtain ⟨x₀, s₀⟩ := r
  have hψr := hψpos (x₀, s₀)
  rcases eq_or_lt_of_le hrC.2.1 with hs0 | hs0
  · have hs0' : s₀ = t₀ := hs0.symm
    have hgr_le : g (x₀, s₀) ≤ m := by
      dsimp [g]
      rw [hs0']
      linarith [hm x₀, mul_pos hδpos (hψpos (x₀, t₀))]
    linarith
  · have hs₀ : s₀ ∈ Ioc t₀ t₁ := ⟨hs0, hrC.2.2⟩
    set κ : ℝ := δ * Real.exp (A * (s₀ - t₀))
    have hκpos : 0 < κ := by positivity
    have hwr : m < w (x₀, s₀) := by
      have : g (x₀, s₀) = w (x₀, s₀) - δ * ψ (x₀, s₀) := rfl
      linarith [mul_pos hδpos hψr]
    have hS := hsub (x₀, s₀) ⟨mem_univ _, hs₀⟩ hwr
    have hGmax : IsLocalMax (fun y => w (y, s₀) - κ * (1 + ‖y‖ ^ 2)) x₀ := by
      refine Filter.eventually_of_mem univ_mem fun y _ => ?_
      have h1 := hglob (y, s₀) ⟨mem_univ _, ⟨hs0.le, hrC.2.2⟩⟩
      simpa [g, ψ, κ, mul_assoc, mul_left_comm, mul_comm] using h1
    have h_a_bd : ∑ i : Fin n, ∑ j : Fin n,
        a (x₀, s₀) i j *
          fderiv ℝ (fderiv ℝ (fun y => w (y, s₀))) x₀ (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) ≤
        2 * κ * Λ₀ * (1 + ‖x₀‖ ^ 2) := by
      have h1 := sum_a_hessian_le_of_isLocalMax_sub_quad
        (hsymm (x₀, s₀) ⟨mem_univ _, hs₀⟩) (hpsd (x₀, s₀) ⟨mem_univ _, hs₀⟩)
        (hwx s₀ hs₀) hGmax
      have h2 := (ha_tr (x₀, s₀) ⟨mem_univ _, hs₀⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left Λ 0) (by positivity))
      calc
        _ ≤ 2 * κ * ∑ i : Fin n, a (x₀, s₀) i i := h1
        _ ≤ 2 * κ * (Λ₀ * (1 + ‖x₀‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * κ * Λ₀ * (1 + ‖x₀‖ ^ 2) := by ring
    have h_b_bd : ∑ i : Fin n,
        b (x₀, s₀) i * fderiv ℝ (fun y => w (y, s₀)) x₀ (EuclideanSpace.single i 1) ≤
        κ * (B₀ + 1) * (1 + ‖x₀‖ ^ 2) := by
      have h1 := sum_b_fderiv_le_of_isLocalMax_sub_quad (hwx s₀ hs₀) hκpos.le hGmax
        (b (x₀, s₀))
      have h2 := (hb (x₀, s₀) ⟨mem_univ _, hs₀⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left B 0) (by positivity))
      calc
        _ ≤ κ * (∑ i : Fin n, b (x₀, s₀) i ^ 2 + ‖x₀‖ ^ 2) := h1
        _ ≤ κ * (B₀ * (1 + ‖x₀‖ ^ 2) + (1 + ‖x₀‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hκpos.le
        _ = κ * (B₀ + 1) * (1 + ‖x₀‖ ^ 2) := by ring
    have hdt : κ * A * (1 + ‖x₀‖ ^ 2) ≤
        derivWithin (fun s => w (x₀, s)) (Ioc t₀ t₁) s₀ := by
      have hd1 : HasDerivWithinAt (fun s => w (x₀, s))
          (derivWithin (fun s => w (x₀, s)) (Ioc t₀ t₁) s₀) (Ioc t₀ t₁) s₀ :=
        ((hwt x₀) s₀ hs₀).hasDerivWithinAt
      have hd2 : HasDerivWithinAt (fun s : ℝ => δ * (Real.exp (A * (s - t₀)) * (1 + ‖x₀‖ ^ 2)))
          (κ * A * (1 + ‖x₀‖ ^ 2)) (Ioc t₀ t₁) s₀ := by
        have hline : HasDerivAt (fun s : ℝ => A * (s - t₀)) A s₀ := by
          simpa using ((hasDerivAt_id s₀).sub_const t₀).const_mul A
        have hexp : HasDerivAt (fun s : ℝ => Real.exp (A * (s - t₀)))
            (Real.exp (A * (s₀ - t₀)) * A) s₀ := hline.exp
        have hmul := ((hexp.mul_const (1 + ‖x₀‖ ^ 2)).const_mul δ).hasDerivWithinAt
          (s := Ioc t₀ t₁)
        refine hmul.congr_deriv ?_
        dsimp [κ]
        ring
      have hnonneg := nonneg_of_hasDerivWithinAt_Ioc_of_isMaxOn_Ioc hs₀
        (ψ := fun s => w (x₀, s) - δ * (Real.exp (A * (s - t₀)) * (1 + ‖x₀‖ ^ 2)))
        (fun s hs => hglob (x₀, s) ⟨mem_univ _, hs⟩) (hd1.sub hd2)
      linarith
    have hstrict : 0 < κ * (1 + ‖x₀‖ ^ 2) := mul_pos hκpos (by positivity)
    dsimp only at hS
    have hcontra : derivWithin (fun s => w (x₀, s)) (Ioc t₀ t₁) s₀ -
        (∑ i : Fin n, ∑ j : Fin n,
          a (x₀, s₀) i j *
            fderiv ℝ (fderiv ℝ (fun y => w (y, s₀))) x₀ (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) -
        (∑ i : Fin n,
          b (x₀, s₀) i * fderiv ℝ (fun y => w (y, s₀)) x₀ (EuclideanSpace.single i 1)) ≥
        κ * (1 + ‖x₀‖ ^ 2) := by
      have hA_eq : A = 2 * Λ₀ + B₀ + 2 := rfl
      linarith
    linarith

private theorem operator_exp_sub {n : ℕ} {t₀ t₁ γ K : ℝ}
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableOn ℝ (fun s => u (x, s)) (Ioc t₀ t₁))
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ Set.univ ×ˢ Ioc t₀ t₁) :
    let w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q =>
      Real.exp (-γ * (q.2 - t₀)) * u q - K * (q.2 - t₀)
    derivWithin (fun s => w (p.1, s)) (Ioc t₀ t₁) p.2 -
      (∑ i : Fin n, ∑ j : Fin n,
        a p i j *
          fderiv ℝ (fderiv ℝ (fun y => w (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) -
      (∑ i : Fin n, b p i * fderiv ℝ (fun y => w (y, p.2)) p.1 (EuclideanSpace.single i 1)) =
      Real.exp (-γ * (p.2 - t₀)) *
        ((derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2 -
          (∑ i : Fin n, ∑ j : Fin n,
            a p i j *
              fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) -
          (∑ i : Fin n, b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
          c p * u p) +
        (c p - γ) * u p) - K := by
  intro w
  set e : ℝ := Real.exp (-γ * (p.2 - t₀))
  have hs : p.2 ∈ Ioc t₀ t₁ := hp.2
  have hdt : HasDerivWithinAt (fun s => w (p.1, s))
      (e * derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2 - e * γ * u p - K)
      (Ioc t₀ t₁) p.2 := by
    have hu_t : HasDerivWithinAt (fun s => u (p.1, s))
        (derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2) (Ioc t₀ t₁) p.2 :=
      ((hut p.1) p.2 hs).hasDerivWithinAt
    have he_t : HasDerivWithinAt (fun s => Real.exp (-γ * (s - t₀))) (e * (-γ)) (Ioc t₀ t₁) p.2 :=
      (((((hasDerivAt_id p.2).sub_const t₀).const_mul (-γ)).exp).hasDerivWithinAt).congr_deriv
        (by simp [e])
    have hK_t : HasDerivWithinAt (fun s => K * (s - t₀)) K (Ioc t₀ t₁) p.2 := by
      have h1 := ((hasDerivAt_id p.2).sub_const t₀).const_mul K
      simpa using h1.hasDerivWithinAt (s := Ioc t₀ t₁)
    refine ((he_t.mul hu_t).sub hK_t).congr_deriv ?_
    dsimp [e]
    ring
  have hwt_eq : derivWithin (fun s => w (p.1, s)) (Ioc t₀ t₁) p.2 =
      e * derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2 - e * γ * u p - K :=
    hdt.derivWithin (uniqueDiffOn_Ioc t₀ t₁ _ hs)
  have huf : ContDiff ℝ 2 (fun y => u (y, p.2)) := hux p.2 hs
  have hfd1_fun : fderiv ℝ (fun y => w (y, p.2)) =
      fun y => e • fderiv ℝ (fun z => u (z, p.2)) y := by
    ext y v
    have hd : DifferentiableAt ℝ (fun z => u (z, p.2)) y := huf.differentiable (by simp) y
    have h1 : HasFDerivAt (fun z => e * u (z, p.2) - K * (p.2 - t₀))
        (e • fderiv ℝ (fun z => u (z, p.2)) y) y :=
      (hd.hasFDerivAt.const_mul e).sub_const (K * (p.2 - t₀))
    exact congrArg (fun L => L v) h1.fderiv
  have hfd1_pt : ∀ v, fderiv ℝ (fun y => w (y, p.2)) p.1 v =
      e * fderiv ℝ (fun z => u (z, p.2)) p.1 v := fun v => by
    rw [hfd1_fun]
    rfl
  have hfd2_pt : ∀ v₁ v₂,
      fderiv ℝ (fderiv ℝ (fun y => w (y, p.2))) p.1 v₁ v₂ =
        e * fderiv ℝ (fderiv ℝ (fun z => u (z, p.2))) p.1 v₁ v₂ := fun v₁ v₂ => by
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun z => u (z, p.2))) p.1 :=
      (huf.contDiffAt.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun z => e • fderiv ℝ (fun y => u (y, p.2)) z)
        (e • fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1) p.1 :=
      hd2.hasFDerivAt.const_smul e
    rw [hfd1_fun, h1.fderiv]
    rfl
  simp_rw [hwt_eq, hfd1_pt, hfd2_pt, ← mul_assoc, mul_comm (a p _ _) e, mul_comm (b p _) e,
    mul_assoc, ← Finset.mul_sum]
  dsimp [e]
  ring

private theorem operator_neg {n : ℕ} {t₀ t₁ : ℝ}
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (fun x => u (x, t)))
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ Set.univ ×ˢ Ioc t₀ t₁) :
    derivWithin (fun s => -u (p.1, s)) (Ioc t₀ t₁) p.2 -
      (∑ i : Fin n, ∑ j : Fin n,
        a p i j *
          fderiv ℝ (fderiv ℝ (fun y => -u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) -
      (∑ i : Fin n, b p i * fderiv ℝ (fun y => -u (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
      c p * (-u p) =
      -(derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
        c p * u p) := by
  have hdt : derivWithin (fun s => -u (p.1, s)) (Ioc t₀ t₁) p.2 =
      -derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2 := by
    simp [derivWithin.fun_neg]
  have huf : ContDiff ℝ 2 (fun y => u (y, p.2)) := hux p.2 hp.2
  have hfd1_fun : fderiv ℝ (fun y => -u (y, p.2)) = -fderiv ℝ (fun y => u (y, p.2)) := by
    ext y v
    simp [fderiv_fun_neg]
  have hfd1_pt : ∀ v, fderiv ℝ (fun y => -u (y, p.2)) p.1 v =
      -fderiv ℝ (fun y => u (y, p.2)) p.1 v := fun v => by simp [fderiv_fun_neg]
  have hfd2_pt : ∀ v₁ v₂,
      fderiv ℝ (fderiv ℝ (fun y => -u (y, p.2))) p.1 v₁ v₂ =
        -fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 v₁ v₂ := fun v₁ v₂ => by
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 :=
      (huf.contDiffAt.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
    rw [hfd1_fun, fderiv_neg, neg_apply, neg_apply]
  simp_rw [hdt, hfd2_pt, hfd1_pt, mul_neg, Finset.sum_neg_distrib]
  ring

private theorem operator_sub {n : ℕ} {t₀ t₁ : ℝ}
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableOn ℝ (fun s => u (x, s)) (Ioc t₀ t₁))
    (hvx : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (fun x => v (x, t)))
    (hvt : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableOn ℝ (fun s => v (x, s)) (Ioc t₀ t₁))
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ Set.univ ×ˢ Ioc t₀ t₁) :
    derivWithin (fun s => u (p.1, s) - v (p.1, s)) (Ioc t₀ t₁) p.2 -
      (∑ i : Fin n, ∑ j : Fin n,
        a p i j *
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2) - v (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) -
      (∑ i : Fin n, b p i *
        fderiv ℝ (fun y => u (y, p.2) - v (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
      c p * (u p - v p) =
      (derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
        c p * u p) -
      (derivWithin (fun s => v (p.1, s)) (Ioc t₀ t₁) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, b p i * fderiv ℝ (fun y => v (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
        c p * v p) := by
  have hs := hp.2
  have hd1 := ((hut p.1) p.2 hs).hasDerivWithinAt
  have hd2 := ((hvt p.1) p.2 hs).hasDerivWithinAt
  have hdt : derivWithin (fun s => u (p.1, s) - v (p.1, s)) (Ioc t₀ t₁) p.2 =
      derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2 -
        derivWithin (fun s => v (p.1, s)) (Ioc t₀ t₁) p.2 :=
    (hd1.sub hd2).derivWithin (uniqueDiffOn_Ioc t₀ t₁ _ hs)
  have hfd1 : fderiv ℝ (fun y => u (y, p.2) - v (y, p.2)) p.1 =
      fderiv ℝ (fun y => u (y, p.2)) p.1 - fderiv ℝ (fun y => v (y, p.2)) p.1 :=
    fderiv_fun_sub ((hux p.2 hs).differentiable (by simp) p.1)
      ((hvx p.2 hs).differentiable (by simp) p.1)
  have hfd2 : ∀ v₁ v₂,
      fderiv ℝ (fderiv ℝ (fun y => u (y, p.2) - v (y, p.2))) p.1 v₁ v₂ =
        fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 v₁ v₂ -
          fderiv ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1 v₁ v₂ :=
    fderiv_fderiv_sub_apply' (hux p.2 hs) (hvx p.2 hs) p.1
  simp_rw [hdt, hfd2, hfd1, sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem trace_bdd_of_entry_bdd {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ} {Λ : ℝ}
    (ha : ∀ p ∈ S, ∀ i j : Fin n, |a p i j| ≤ Λ) :
    ∀ p ∈ S, ∑ i : Fin n, a p i i ≤ (n * max Λ 0) * (1 + ‖p.1‖ ^ 2) := fun p hp => by
  have h1 : ∑ i : Fin n, a p i i ≤ ∑ _i : Fin n, max Λ 0 :=
    Finset.sum_le_sum fun i _ => ((le_abs_self _).trans (ha p hp i i)).trans (le_max_left _ _)
  have h2 : (∑ _i : Fin n, max Λ 0) = (n : ℝ) * max Λ 0 := by simp
  have h3 : 0 ≤ (n : ℝ) * max Λ 0 := mul_nonneg (Nat.cast_nonneg n) (le_max_right _ _)
  calc
    ∑ i : Fin n, a p i i ≤ (n : ℝ) * max Λ 0 := h1.trans_eq h2
    _ ≤ ((n : ℝ) * max Λ 0) * (1 + ‖p.1‖ ^ 2) :=
      le_mul_of_one_le_right h3 (by linarith [sq_nonneg ‖p.1‖])

private theorem drift_bdd_of_entry_bdd {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ} {B : ℝ}
    (hb : ∀ p ∈ S, ∀ i : Fin n, |b p i| ≤ B) :
    ∀ p ∈ S, ∑ i : Fin n, b p i ^ 2 ≤ (n * max B 0 ^ 2) * (1 + ‖p.1‖ ^ 2) := fun p hp => by
  have h1 : ∑ i : Fin n, b p i ^ 2 ≤ ∑ _i : Fin n, max B 0 ^ 2 :=
    Finset.sum_le_sum fun i _ => by
      have hi : |b p i| ≤ max B 0 := (hb p hp i).trans (le_max_left _ _)
      rw [← sq_abs (b p i)]
      exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  have h2 : (∑ _i : Fin n, max B 0 ^ 2) = (n : ℝ) * max B 0 ^ 2 := by simp
  have h3 : 0 ≤ (n : ℝ) * max B 0 ^ 2 := by positivity
  calc
    ∑ i : Fin n, b p i ^ 2 ≤ (n : ℝ) * max B 0 ^ 2 := h1.trans_eq h2
    _ ≤ ((n : ℝ) * max B 0 ^ 2) * (1 + ‖p.1‖ ^ 2) :=
      le_mul_of_one_le_right h3 (by linarith [sq_nonneg ‖p.1‖])

private theorem subquad_of_bddAbove {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hu : BddAbove (u '' S)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ p ∈ S, u p ≤ C + ε * ‖p.1‖ ^ 2 := fun ε hε => by
  obtain ⟨C, hC⟩ := hu
  exact ⟨C, fun p hp => (hC ⟨p, hp, rfl⟩).trans (by linarith [mul_nonneg hε.le (sq_nonneg ‖p.1‖)])⟩

private theorem subquad_neg_of_bddBelow {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hu : BddBelow (u '' S)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ p ∈ S, -u p ≤ C + ε * ‖p.1‖ ^ 2 := fun ε hε => by
  obtain ⟨C, hC⟩ := hu
  exact ⟨-C, fun p hp => by
    have := hC ⟨p, hp, rfl⟩
    linarith [mul_nonneg hε.le (sq_nonneg ‖p.1‖)]⟩

private theorem subquad_sub_of_subquad {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ p ∈ S, u p ≤ C + ε * ‖p.1‖ ^ 2)
    (hv : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ p ∈ S, -v p ≤ C + ε * ‖p.1‖ ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ p ∈ S, u p - v p ≤ C + ε * ‖p.1‖ ^ 2 := fun ε hε => by
  obtain ⟨Cu, hCu⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨Cv, hCv⟩ := hv (ε / 2) (half_pos hε)
  refine ⟨Cu + Cv, fun p hp => ?_⟩
  linarith [hCu p hp, hCv p hp]

/-! ### 1. One-sided bound on `ℝⁿ × [t₀, t₁]` -/

/-- **Whole-space parabolic one-sided bound (general growth version).**
For a degenerate linear parabolic operator `P u = uₜ - aⁱʲ ∂ᵢⱼ u - bⁱ ∂ᵢ u - c u` on
`ℝⁿ × [t₀, t₁]` with symmetric positive semidefinite `a` (`∑ᵢ aⁱⁱ ≤ Λ(1 + ‖x‖²)`), linear drift
`∑ᵢ |bⁱ|² ≤ B(1 + ‖x‖²)`, and `c ≤ γ` (`γ ≥ 0`): if `u` is continuous on `ℝⁿ × [t₀, t₁]`, `C²` in
`x` and differentiable in `t` on `(t₀, t₁]`, has subquadratic upper growth at spatial infinity,
`P u ≤ K`, and `u(·, t₀) ≤ M` with `K, M ≥ 0`, then
`u(x, t) ≤ exp (γ (t - t₀)) (M + (t - t₀) K)` on `ℝⁿ × [t₀, t₁]`. -/
theorem whole_space_parabolic_one_sided_bound_subquadratic {n : ℕ} {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Λ B γ : ℝ} (hγ : 0 ≤ γ)
    (hsymm : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i j : Fin n, a p i j = a p j i)
    (hpsd : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ ξ : Fin n → ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j)
    (ha_tr : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∑ i : Fin n, a p i i ≤ Λ * (1 + ‖p.1‖ ^ 2))
    (hb : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∑ i : Fin n, b p i ^ 2 ≤ B * (1 + ‖p.1‖ ^ 2))
    (hc : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, c p ≤ γ)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableOn ℝ (fun s => u (x, s)) (Ioc t₀ t₁))
    (huc : ContinuousOn u (Set.univ ×ˢ Icc t₀ t₁))
    (hsubquad : ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ p ∈ Set.univ ×ˢ Icc t₀ t₁, u p ≤ C + ε * ‖p.1‖ ^ 2)
    {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hpde : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁,
      derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
        c p * u p ≤ K)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin n), u (x, t₀) ≤ M) :
    ∀ p ∈ Set.univ ×ˢ Icc t₀ t₁,
      u p ≤ Real.exp (γ * (p.2 - t₀)) * (M + (p.2 - t₀) * K) := by
  let w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q =>
    Real.exp (-γ * (q.2 - t₀)) * u q - K * (q.2 - t₀)
  have hw_le : ∀ p ∈ Set.univ ×ˢ Icc t₀ t₁, w p ≤ M := by
    refine core_whole_space_max_subquadratic ht₀₁ hsymm hpsd ha_tr hb ?_ ?_ ?_ ?_ ?_ ?_
    · intro t ht
      dsimp only [w]
      exact (contDiff_const.mul (hux t ht)).sub contDiff_const
    · intro x s hs
      have h1 : DifferentiableWithinAt ℝ (fun r => Real.exp (-γ * (r - t₀))) (Ioc t₀ t₁) s := by
        have h : DifferentiableAt ℝ (fun r : ℝ => Real.exp (-γ * (r - t₀))) s := by fun_prop
        exact h.differentiableWithinAt
      have h2 := h1.mul (hut x s hs)
      have h3 : DifferentiableWithinAt ℝ (fun r : ℝ => K * (r - t₀)) (Ioc t₀ t₁) s := by
        have h : DifferentiableAt ℝ (fun r : ℝ => K * (r - t₀)) s := by fun_prop
        exact h.differentiableWithinAt
      exact h2.sub h3
    · have hcont_e : Continuous fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
          Real.exp (-γ * (q.2 - t₀)) := by fun_prop
      have hcont_K : Continuous fun q : EuclideanSpace ℝ (Fin n) × ℝ => K * (q.2 - t₀) := by
        fun_prop
      exact (hcont_e.continuousOn.mul huc).sub hcont_K.continuousOn
    · intro ε hε
      obtain ⟨C, hC⟩ := hsubquad ε hε
      refine ⟨max C 0, fun p hp => ?_⟩
      have he_pos : 0 < Real.exp (-γ * (p.2 - t₀)) := Real.exp_pos _
      have he_le : Real.exp (-γ * (p.2 - t₀)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ)
          (sub_nonneg.mpr hp.2.1))
      have hK_nn : 0 ≤ K * (p.2 - t₀) := mul_nonneg hK (sub_nonneg.mpr hp.2.1)
      have hu_p : u p ≤ max C 0 + ε * ‖p.1‖ ^ 2 :=
        by linarith [hC p hp, le_max_left C 0]
      have hnn : 0 ≤ max C 0 + ε * ‖p.1‖ ^ 2 :=
        add_nonneg (le_max_right _ _) (mul_nonneg hε.le (sq_nonneg _))
      calc
        Real.exp (-γ * (p.2 - t₀)) * u p - K * (p.2 - t₀)
            ≤ 1 * (max C 0 + ε * ‖p.1‖ ^ 2) - 0 := by
              nlinarith
        _ = max C 0 + ε * ‖p.1‖ ^ 2 := by ring
    · intro x
      simpa [w] using hinit x
    · intro p hp hgt
      rw [operator_exp_sub (c := c) hux hut hp]
      have he_pos : 0 < Real.exp (-γ * (p.2 - t₀)) := Real.exp_pos _
      have he_le : Real.exp (-γ * (p.2 - t₀)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ)
          (sub_nonneg.mpr hp.2.1.le))
      have hK_nn : 0 ≤ K * (p.2 - t₀) := mul_nonneg hK (sub_nonneg.mpr hp.2.1.le)
      have hu_pos : 0 < u p := by
        have h1 : 0 < Real.exp (-γ * (p.2 - t₀)) * u p := by
          dsimp [w] at hgt
          linarith
        exact pos_of_mul_pos_right h1 he_pos.le
      have h_cg : (c p - γ) * u p ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hc p hp)) hu_pos.le
      have h_pK : Real.exp (-γ * (p.2 - t₀)) *
          ((derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2 -
            (∑ i : Fin n, ∑ j : Fin n,
              a p i j *
                fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1)) -
            (∑ i : Fin n, b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
            c p * u p) + (c p - γ) * u p) ≤ Real.exp (-γ * (p.2 - t₀)) * K := by
        refine mul_le_mul_of_nonneg_left ?_ he_pos.le
        linarith [hpde p hp]
      nlinarith
  intro p hp
  have h1 := hw_le p hp
  dsimp [w] at h1
  have h_eq : Real.exp (γ * (p.2 - t₀)) * (Real.exp (-γ * (p.2 - t₀)) * u p) = u p := by
    rw [← mul_assoc, ← Real.exp_add]
    simp
  have hexp_pos : 0 ≤ Real.exp (γ * (p.2 - t₀)) := (Real.exp_pos _).le
  have hmul := mul_le_mul_of_nonneg_left (show Real.exp (-γ * (p.2 - t₀)) * u p ≤
    M + (p.2 - t₀) * K by linarith) hexp_pos
  rwa [h_eq] at hmul

/-- **Whole-space parabolic one-sided bound (bounded coefficients and bounded-above `u`).** -/
theorem whole_space_parabolic_one_sided_bound {n : ℕ} {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Λ B γ : ℝ} (hγ : 0 ≤ γ)
    (hsymm : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i j : Fin n, a p i j = a p j i)
    (hpsd : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ ξ : Fin n → ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j)
    (ha : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i j : Fin n, |a p i j| ≤ Λ)
    (hb : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i : Fin n, |b p i| ≤ B)
    (hc : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, c p ≤ γ)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableOn ℝ (fun s => u (x, s)) (Ioc t₀ t₁))
    (huc : ContinuousOn u (Set.univ ×ˢ Icc t₀ t₁))
    (hbdd : BddAbove (u '' (Set.univ ×ˢ Icc t₀ t₁)))
    {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hpde : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁,
      derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
        c p * u p ≤ K)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin n), u (x, t₀) ≤ M) :
    ∀ p ∈ Set.univ ×ˢ Icc t₀ t₁,
      u p ≤ Real.exp (γ * (p.2 - t₀)) * (M + (p.2 - t₀) * K) :=
  whole_space_parabolic_one_sided_bound_subquadratic ht₀₁ hγ hsymm hpsd
    (trace_bdd_of_entry_bdd ha) (drift_bdd_of_entry_bdd hb) hc hux hut huc
    (subquad_of_bddAbove hbdd) hK hM hpde hinit

/-! ### 2. Two-sided and supremum bounds on `ℝⁿ × [t₀, t₁]` -/

/-- **Whole-space parabolic two-sided bound (general growth version).**
Under subquadratic growth of `|u|` in space, `|P u| ≤ K`, and `|u(·, t₀)| ≤ M` (`K, M ≥ 0`),
`|u(x, t)| ≤ exp (γ (t - t₀)) (M + (t - t₀) K)` on `ℝⁿ × [t₀, t₁]`. -/
theorem whole_space_parabolic_two_sided_bound_subquadratic {n : ℕ} {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Λ B γ : ℝ} (hγ : 0 ≤ γ)
    (hsymm : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i j : Fin n, a p i j = a p j i)
    (hpsd : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ ξ : Fin n → ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j)
    (ha_tr : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∑ i : Fin n, a p i i ≤ Λ * (1 + ‖p.1‖ ^ 2))
    (hb : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∑ i : Fin n, b p i ^ 2 ≤ B * (1 + ‖p.1‖ ^ 2))
    (hc : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, c p ≤ γ)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableOn ℝ (fun s => u (x, s)) (Ioc t₀ t₁))
    (huc : ContinuousOn u (Set.univ ×ˢ Icc t₀ t₁))
    (hsubquad : ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ p ∈ Set.univ ×ˢ Icc t₀ t₁, |u p| ≤ C + ε * ‖p.1‖ ^ 2)
    {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hpde : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁,
      |derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
        c p * u p| ≤ K)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin n), |u (x, t₀)| ≤ M) :
    ∀ p ∈ Set.univ ×ˢ Icc t₀ t₁,
      |u p| ≤ Real.exp (γ * (p.2 - t₀)) * (M + (p.2 - t₀) * K) := by
  have hup := whole_space_parabolic_one_sided_bound_subquadratic ht₀₁ hγ hsymm hpsd ha_tr hb hc
    hux hut huc
    (fun ε hε => let ⟨C, hC⟩ := hsubquad ε hε; ⟨C, fun p hp => (le_abs_self _).trans (hC p hp)⟩)
    hK hM (fun p hp => (le_abs_self _).trans (hpde p hp))
    (fun x => (le_abs_self _).trans (hinit x))
  have hdn := whole_space_parabolic_one_sided_bound_subquadratic (u := fun q => -u q) ht₀₁ hγ
    hsymm hpsd ha_tr hb hc (fun t ht => (hux t ht).neg) (fun x => (hut x).neg) huc.neg
    (fun ε hε => let ⟨C, hC⟩ := hsubquad ε hε; ⟨C, fun p hp => (neg_le_abs _).trans (hC p hp)⟩)
    hK hM
    (fun p hp => by
      rw [operator_neg hux hp]
      exact (neg_le_abs _).trans (hpde p hp))
    (fun x => (neg_le_abs _).trans (hinit x))
  exact fun p hp => abs_le.mpr ⟨by linarith [hdn p hp], hup p hp⟩

/-- **Whole-space parabolic two-sided bound (bounded coefficients and bounded `u`).** -/
theorem whole_space_parabolic_two_sided_bound {n : ℕ} {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Λ B γ : ℝ} (hγ : 0 ≤ γ)
    (hsymm : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i j : Fin n, a p i j = a p j i)
    (hpsd : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ ξ : Fin n → ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j)
    (ha : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i j : Fin n, |a p i j| ≤ Λ)
    (hb : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i : Fin n, |b p i| ≤ B)
    (hc : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, c p ≤ γ)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableOn ℝ (fun s => u (x, s)) (Ioc t₀ t₁))
    (huc : ContinuousOn u (Set.univ ×ˢ Icc t₀ t₁))
    (hbdd : ∃ C : ℝ, ∀ p ∈ Set.univ ×ˢ Icc t₀ t₁, |u p| ≤ C)
    {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hpde : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁,
      |derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
        c p * u p| ≤ K)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin n), |u (x, t₀)| ≤ M) :
    ∀ p ∈ Set.univ ×ˢ Icc t₀ t₁,
      |u p| ≤ Real.exp (γ * (p.2 - t₀)) * (M + (p.2 - t₀) * K) :=
  whole_space_parabolic_two_sided_bound_subquadratic ht₀₁ hγ hsymm hpsd
    (trace_bdd_of_entry_bdd ha) (drift_bdd_of_entry_bdd hb) hc hux hut huc
    (fun ε hε => let ⟨C, hC⟩ := hbdd; ⟨C, fun p hp => (hC p hp).trans
      (by linarith [mul_nonneg hε.le (sq_nonneg ‖p.1‖)])⟩)
    hK hM hpde hinit

/-- **Whole-space parabolic supremum bound.**
Assuming `u` is bounded on `ℝⁿ × [t₀, t₁]` and `P u` is bounded on `ℝⁿ × (t₀, t₁]`,
`sup |u| ≤ exp (γ (t₁ - t₀)) (sup |u(·, t₀)| + (t₁ - t₀) sup |P u|)`. -/
theorem whole_space_parabolic_sSup_bound {n : ℕ} {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Λ B γ : ℝ} (hγ : 0 ≤ γ)
    (hsymm : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i j : Fin n, a p i j = a p j i)
    (hpsd : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ ξ : Fin n → ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j)
    (ha : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i j : Fin n, |a p i j| ≤ Λ)
    (hb : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i : Fin n, |b p i| ≤ B)
    (hc : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, c p ≤ γ)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableOn ℝ (fun s => u (x, s)) (Ioc t₀ t₁))
    (huc : ContinuousOn u (Set.univ ×ˢ Icc t₀ t₁))
    (hbdd : ∃ C : ℝ, ∀ p ∈ Set.univ ×ˢ Icc t₀ t₁, |u p| ≤ C)
    (hpde_bdd : ∃ K : ℝ, ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁,
      |derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
        c p * u p| ≤ K) :
    sSup ((fun p => |u p|) '' (Set.univ ×ˢ Icc t₀ t₁)) ≤
      Real.exp (γ * (t₁ - t₀)) *
        (sSup ((fun x => |u (x, t₀)|) '' Set.univ) +
          (t₁ - t₀) * sSup ((fun p =>
            |derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2 -
              (∑ i : Fin n, ∑ j : Fin n,
                a p i j *
                  fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
                    (EuclideanSpace.single j 1)) -
              (∑ i : Fin n,
                b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
              c p * u p|) '' (Set.univ ×ˢ Ioc t₀ t₁))) := by
  let M : ℝ := sSup ((fun x => |u (x, t₀)|) '' Set.univ)
  let S_P : Set ℝ := (fun p =>
    |derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2 -
      (∑ i : Fin n, ∑ j : Fin n,
        a p i j *
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) -
      (∑ i : Fin n, b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
      c p * u p|) '' (Set.univ ×ˢ Ioc t₀ t₁)
  let K₀ : ℝ := sSup S_P
  let K : ℝ := max K₀ 0
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨K_raw, hK_raw⟩ := hpde_bdd
  have hM_bdd : BddAbove ((fun x => |u (x, t₀)|) '' Set.univ) :=
    ⟨C, by rintro _ ⟨x, _, rfl⟩; exact hC (x, t₀) ⟨mem_univ _, left_mem_Icc.mpr ht₀₁⟩⟩
  have hM_nn : 0 ≤ M :=
    (abs_nonneg (u (0, t₀))).trans (le_csSup hM_bdd ⟨0, mem_univ _, rfl⟩)
  have hM_init : ∀ x : EuclideanSpace ℝ (Fin n), |u (x, t₀)| ≤ M := fun x =>
    le_csSup hM_bdd ⟨x, mem_univ _, rfl⟩
  have hSP_bdd : BddAbove S_P := ⟨K_raw, by rintro _ ⟨p, hp, rfl⟩; exact hK_raw p hp⟩
  have hK_nn : 0 ≤ K := le_max_right _ _
  have hK_pde : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁,
      |derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
        c p * u p| ≤ K := fun p hp =>
    (le_csSup hSP_bdd ⟨p, hp, rfl⟩).trans (le_max_left _ _)
  have h_pt := whole_space_parabolic_two_sided_bound ht₀₁ hγ hsymm hpsd ha hb hc hux hut huc
    ⟨C, hC⟩ hK_nn hM_nn hK_pde hM_init
  have hK_mul_eq : (t₁ - t₀) * K = (t₁ - t₀) * K₀ := by
    rcases eq_or_lt_of_le ht₀₁ with rfl | htlt
    · simp
    · have hne : (Set.univ ×ˢ Ioc t₀ t₁ : Set (EuclideanSpace ℝ (Fin n) × ℝ)).Nonempty :=
        ⟨(0, t₁), ⟨mem_univ _, htlt, le_rfl⟩⟩
      rcases hne with ⟨q, hq⟩
      have hK₀_nn : 0 ≤ K₀ := (abs_nonneg _).trans (le_csSup hSP_bdd ⟨q, hq, rfl⟩)
      simp [K, max_eq_left hK₀_nn]
  refine csSup_le ⟨|u (0, t₀)|, ⟨(0, t₀), ⟨mem_univ _, left_mem_Icc.mpr ht₀₁⟩, rfl⟩⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  have h1 := h_pt p hp
  have hexp_le : Real.exp (γ * (p.2 - t₀)) ≤ Real.exp (γ * (t₁ - t₀)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hp.2.2 t₀) hγ)
  have hlin_le : M + (p.2 - t₀) * K ≤ M + (t₁ - t₀) * K :=
    by linarith [mul_le_mul_of_nonneg_right (sub_le_sub_right hp.2.2 t₀) hK_nn]
  calc
    |u p| ≤ Real.exp (γ * (p.2 - t₀)) * (M + (p.2 - t₀) * K) := h1
    _ ≤ Real.exp (γ * (t₁ - t₀)) * (M + (t₁ - t₀) * K) :=
      mul_le_mul hexp_le hlin_le (add_nonneg hM_nn (mul_nonneg (sub_nonneg.mpr hp.2.1) hK_nn))
        (Real.exp_pos _).le
    _ = Real.exp (γ * (t₁ - t₀)) * (M + (t₁ - t₀) * K₀) := by rw [hK_mul_eq]

/-! ### 3. Comparison and uniqueness on `ℝⁿ × [t₀, t₁]` -/

/-- **Whole-space parabolic comparison principle (general growth version).**
If `u - v` has subquadratic upper growth, `c ≤ γ` (`γ : ℝ` arbitrary), `P u ≤ P v` on
`ℝⁿ × (t₀, t₁]`, and `u(·, t₀) ≤ v(·, t₀)`, then `u ≤ v` on `ℝⁿ × [t₀, t₁]`. -/
theorem whole_space_parabolic_comparison_subquadratic {n : ℕ} {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Λ B γ : ℝ}
    (hsymm : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i j : Fin n, a p i j = a p j i)
    (hpsd : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ ξ : Fin n → ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j)
    (ha_tr : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∑ i : Fin n, a p i i ≤ Λ * (1 + ‖p.1‖ ^ 2))
    (hb : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∑ i : Fin n, b p i ^ 2 ≤ B * (1 + ‖p.1‖ ^ 2))
    (hc : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, c p ≤ γ)
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableOn ℝ (fun s => u (x, s)) (Ioc t₀ t₁))
    (huc : ContinuousOn u (Set.univ ×ˢ Icc t₀ t₁))
    (hvx : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (fun x => v (x, t)))
    (hvt : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableOn ℝ (fun s => v (x, s)) (Ioc t₀ t₁))
    (hvc : ContinuousOn v (Set.univ ×ˢ Icc t₀ t₁))
    (hsubquad : ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ p ∈ Set.univ ×ˢ Icc t₀ t₁, u p - v p ≤ C + ε * ‖p.1‖ ^ 2)
    (hpde : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁,
      derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
        c p * u p ≤
      derivWithin (fun s => v (p.1, s)) (Ioc t₀ t₁) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, b p i * fderiv ℝ (fun y => v (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
        c p * v p)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin n), u (x, t₀) ≤ v (x, t₀)) :
    ∀ p ∈ Set.univ ×ˢ Icc t₀ t₁, u p ≤ v p := by
  have h1 := whole_space_parabolic_one_sided_bound_subquadratic ht₀₁ (γ := max γ 0)
    (le_max_right _ _) hsymm hpsd ha_tr hb (fun p hp => (hc p hp).trans (le_max_left _ _))
    (u := fun q => u q - v q) (fun t ht => (hux t ht).sub (hvx t ht))
    (fun x => (hut x).sub (hvt x)) (huc.sub hvc) hsubquad (K := 0) (M := 0) le_rfl le_rfl
    (fun p hp => by
      rw [operator_sub hux hut hvx hvt hp]
      exact sub_nonpos.mpr (hpde p hp))
    (fun x => sub_nonpos.mpr (hinit x))
  intro p hp
  have := h1 p hp
  simp only [add_zero, mul_zero] at this
  linarith

/-- **Whole-space parabolic comparison principle (bounded coefficients and bounded solutions).** -/
theorem whole_space_parabolic_comparison {n : ℕ} {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Λ B γ : ℝ}
    (hsymm : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i j : Fin n, a p i j = a p j i)
    (hpsd : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ ξ : Fin n → ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j)
    (ha : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i j : Fin n, |a p i j| ≤ Λ)
    (hb : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i : Fin n, |b p i| ≤ B)
    (hc : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, c p ≤ γ)
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableOn ℝ (fun s => u (x, s)) (Ioc t₀ t₁))
    (huc : ContinuousOn u (Set.univ ×ˢ Icc t₀ t₁))
    (hvx : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (fun x => v (x, t)))
    (hvt : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableOn ℝ (fun s => v (x, s)) (Ioc t₀ t₁))
    (hvc : ContinuousOn v (Set.univ ×ˢ Icc t₀ t₁))
    (hu_bdd : BddAbove (u '' (Set.univ ×ˢ Icc t₀ t₁)))
    (hv_bdd : BddBelow (v '' (Set.univ ×ˢ Icc t₀ t₁)))
    (hpde : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁,
      derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
        c p * u p ≤
      derivWithin (fun s => v (p.1, s)) (Ioc t₀ t₁) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, b p i * fderiv ℝ (fun y => v (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
        c p * v p)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin n), u (x, t₀) ≤ v (x, t₀)) :
    ∀ p ∈ Set.univ ×ˢ Icc t₀ t₁, u p ≤ v p :=
  whole_space_parabolic_comparison_subquadratic ht₀₁ hsymm hpsd
    (trace_bdd_of_entry_bdd ha) (drift_bdd_of_entry_bdd hb) hc hux hut huc hvx hvt hvc
    (subquad_sub_of_subquad (subquad_of_bddAbove hu_bdd) (subquad_neg_of_bddBelow hv_bdd))
    hpde hinit

/-- **Whole-space parabolic uniqueness (general growth version).** -/
theorem whole_space_parabolic_uniqueness_subquadratic {n : ℕ} {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Λ B γ : ℝ}
    (hsymm : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i j : Fin n, a p i j = a p j i)
    (hpsd : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ ξ : Fin n → ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j)
    (ha_tr : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∑ i : Fin n, a p i i ≤ Λ * (1 + ‖p.1‖ ^ 2))
    (hb : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∑ i : Fin n, b p i ^ 2 ≤ B * (1 + ‖p.1‖ ^ 2))
    (hc : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, c p ≤ γ)
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableOn ℝ (fun s => u (x, s)) (Ioc t₀ t₁))
    (huc : ContinuousOn u (Set.univ ×ˢ Icc t₀ t₁))
    (hvx : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (fun x => v (x, t)))
    (hvt : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableOn ℝ (fun s => v (x, s)) (Ioc t₀ t₁))
    (hvc : ContinuousOn v (Set.univ ×ˢ Icc t₀ t₁))
    (hsubquad : ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ p ∈ Set.univ ×ˢ Icc t₀ t₁, |u p - v p| ≤ C + ε * ‖p.1‖ ^ 2)
    (hpde : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁,
      derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
        c p * u p =
      derivWithin (fun s => v (p.1, s)) (Ioc t₀ t₁) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, b p i * fderiv ℝ (fun y => v (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
        c p * v p)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin n), u (x, t₀) = v (x, t₀)) :
    ∀ p ∈ Set.univ ×ˢ Icc t₀ t₁, u p = v p := by
  have h1 := whole_space_parabolic_comparison_subquadratic ht₀₁ hsymm hpsd ha_tr hb hc
    hux hut huc hvx hvt hvc
    (fun ε hε => let ⟨C, hC⟩ := hsubquad ε hε; ⟨C, fun p hp => (le_abs_self _).trans (hC p hp)⟩)
    (fun p hp => (hpde p hp).le) (fun x => (hinit x).le)
  have h2 := whole_space_parabolic_comparison_subquadratic ht₀₁ hsymm hpsd ha_tr hb hc
    hvx hvt hvc hux hut huc
    (fun ε hε => by
      obtain ⟨C, hC⟩ := hsubquad ε hε
      exact ⟨C, fun p hp => by linarith [abs_le.mp (hC p hp)]⟩)
    (fun p hp => (hpde p hp).symm.le) (fun x => (hinit x).symm.le)
  exact fun p hp => le_antisymm (h1 p hp) (h2 p hp)

/-- **Whole-space parabolic uniqueness (bounded coefficients and bounded solutions).** -/
theorem whole_space_parabolic_uniqueness {n : ℕ} {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {Λ B γ : ℝ}
    (hsymm : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i j : Fin n, a p i j = a p j i)
    (hpsd : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ ξ : Fin n → ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a p i j * ξ i * ξ j)
    (ha : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i j : Fin n, |a p i j| ≤ Λ)
    (hb : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, ∀ i : Fin n, |b p i| ≤ B)
    (hc : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁, c p ≤ γ)
    {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hux : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (fun x => u (x, t)))
    (hut : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableOn ℝ (fun s => u (x, s)) (Ioc t₀ t₁))
    (huc : ContinuousOn u (Set.univ ×ˢ Icc t₀ t₁))
    (hvx : ∀ t ∈ Ioc t₀ t₁, ContDiff ℝ 2 (fun x => v (x, t)))
    (hvt : ∀ x : EuclideanSpace ℝ (Fin n), DifferentiableOn ℝ (fun s => v (x, s)) (Ioc t₀ t₁))
    (hvc : ContinuousOn v (Set.univ ×ˢ Icc t₀ t₁))
    (hu_bdd : ∃ C : ℝ, ∀ p ∈ Set.univ ×ˢ Icc t₀ t₁, |u p| ≤ C)
    (hv_bdd : ∃ C : ℝ, ∀ p ∈ Set.univ ×ˢ Icc t₀ t₁, |v p| ≤ C)
    (hu_eq : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁,
      derivWithin (fun s => u (p.1, s)) (Ioc t₀ t₁) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, b p i * fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
        c p * u p = f p)
    (hv_eq : ∀ p ∈ Set.univ ×ˢ Ioc t₀ t₁,
      derivWithin (fun s => v (p.1, s)) (Ioc t₀ t₁) p.2 -
        (∑ i : Fin n, ∑ j : Fin n,
          a p i j *
            fderiv ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1 (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) -
        (∑ i : Fin n, b p i * fderiv ℝ (fun y => v (y, p.2)) p.1 (EuclideanSpace.single i 1)) -
        c p * v p = f p)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin n), u (x, t₀) = v (x, t₀)) :
    ∀ p ∈ Set.univ ×ˢ Icc t₀ t₁, u p = v p :=
  whole_space_parabolic_uniqueness_subquadratic ht₀₁ hsymm hpsd
    (trace_bdd_of_entry_bdd ha) (drift_bdd_of_entry_bdd hb) hc hux hut huc hvx hvt hvc
    (fun ε hε => by
      obtain ⟨Cu, hCu⟩ := hu_bdd
      obtain ⟨Cv, hCv⟩ := hv_bdd
      exact ⟨Cu + Cv, fun p hp => (abs_sub (u p) (v p)).trans
        (by linarith [hCu p hp, hCv p hp, mul_nonneg hε.le (sq_nonneg ‖p.1‖)])⟩)
    (fun p hp => (hu_eq p hp).trans (hv_eq p hp).symm) hinit

end PDEBase.Parabolic

end
