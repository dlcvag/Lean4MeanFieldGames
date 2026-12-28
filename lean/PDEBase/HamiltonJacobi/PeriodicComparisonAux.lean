/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Periodic functions and test functions for the periodic comparison principle

Helpers for `PDEBase.HamiltonJacobi.PeriodicComparisonLipschitz`: a continuous function on
`[0, T] × ℝ^d` that is `ℤ^d`-periodic in space is bounded and uniformly continuous, a `C²`
Hamiltonian that is periodic in `x` is Lipschitz in `x` on every ball of momenta, and the two
families of test functions of the doubling of variables, with their derivatives.

* `PDEBase.HamiltonJacobi.PeriodicComparison.exists_bound_of_periodic_continuousOn`
* `PDEBase.HamiltonJacobi.PeriodicComparison.uniformContinuousOn_of_periodic_continuousOn`
* `PDEBase.HamiltonJacobi.PeriodicComparison.exists_spatial_lip_H_on_ball`
* `PDEBase.HamiltonJacobi.PeriodicComparison.subTest`, `supTest`: the test functions
  `c + (|x - y₀|² + (t - s₀)²) / (2α) + γ t + μ / (T - t)` and its mirror image, smooth for
  `t ≠ T`, with their derivatives `subTest_fderiv` and `supTest_fderiv`.

The argument is adapted from the periodic comparison of a private formalization of
arXiv:2612.09142, repaired onto the library's viscosity definitions.
-/

open Set Metric Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi.PeriodicComparison

variable {d : ℕ}

/-- The integer lattice vector `(k i)_i` of `ℝ^d`. -/
def latticeOf (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => ((k i : ℤ) : ℝ))

/-- The lattice vector of coordinatewise integer parts, so that `x - floorShift x` lies in the
unit cube. -/
def floorShift (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
    latticeOf (fun i => ⌊x i⌋)

/-- Subtracting a lattice vector does not change the value of a periodic function. -/
theorem apply_sub_latticeOf {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AnalysisBase.Domains.IsPeriodic f) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) : f (x - latticeOf k) = f x := by
  have h : f (x - latticeOf k + latticeOf k) = f (x - latticeOf k) := hf k _
  rw [sub_add_cancel] at h
  exact h.symm

/-- A periodic function takes the same value at `x` and at its reduction to the unit cube. -/
theorem apply_sub_floorShift {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AnalysisBase.Domains.IsPeriodic f) (x : EuclideanSpace ℝ (Fin d)) :
    f (x - floorShift x) = f x :=
  apply_sub_latticeOf hf x _

/-- Every point of the reduction `x - floorShift x` has norm at most `√d`. -/
theorem norm_sub_floorShift_le (x : EuclideanSpace ℝ (Fin d)) : ‖x - floorShift x‖ ≤
    Real.sqrt d := by
  have hsq : ‖x - floorShift x‖ ^ 2 ≤ (d : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖(x - floorShift x) i‖ ^ 2
        ≤ ∑ _i : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : (x - floorShift x) i = Int.fract (x i) := rfl
          rw [hi, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
          nlinarith [Int.fract_nonneg (x i), Int.fract_lt_one (x i)]
      _ = (d : ℝ) := by simp
  exact Real.le_sqrt_of_sq_le hsq

/-- A continuous function on `[0, T] × ℝ^d` that is `ℤ^d`-periodic in space is bounded. -/
theorem exists_bound_of_periodic_continuousOn {T : ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hu_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (t, x))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d), |u (t, x)| ≤ M := by
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
      Icc 0 T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hsub : K ⊆ Icc 0 T ×ˢ univ := fun q hq ↦ ⟨hq.1, mem_univ _⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hu_cont.mono hsub)
  refine ⟨max C 0, le_max_right _ _, fun t ht x ↦ ?_⟩
  have hmem : (t, x - floorShift x) ∈ K :=
    ⟨ht, by simpa [mem_closedBall, dist_zero_right] using norm_sub_floorShift_le x⟩
  have h1 := hC _ hmem
  rw [Real.norm_eq_abs] at h1
  have heq : u (t, x - floorShift x) = u (t, x) := apply_sub_floorShift (hu_per t ht) x
  rw [heq] at h1
  exact h1.trans (le_max_left _ _)

/-- A continuous function on `[0, T] × ℝ^d` that is `ℤ^d`-periodic in space is uniformly
continuous in space-time. -/
theorem uniformContinuousOn_of_periodic_continuousOn {T : ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T ×ˢ univ))
    (hu_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (t, x))) :
    ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d),
        |t₁ - t₂| < ρ → ‖x₁ - x₂‖ < ρ → |u (t₁, x₁) - u (t₂, x₂)| < ε := by
  intro ε hε
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
      Icc 0 T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d + 1)
  have hK_cpt : IsCompact K :=
      isCompact_Icc.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) _)
  have hK_sub : K ⊆ Icc 0 T ×ˢ univ := fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have huc := hK_cpt.uniformContinuousOn_of_continuous (hu_cont.mono hK_sub)
  obtain ⟨ρ₀, hρ₀, huc_ρ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨min ρ₀ 1, lt_min hρ₀ zero_lt_one, fun t₁ ht₁ t₂ ht₂ x₁ x₂ hts hxy ↦ ?_⟩
  let x₁' : EuclideanSpace ℝ (Fin d) := x₁ - floorShift x₁
  let x₂' : EuclideanSpace ℝ (Fin d) := x₂ - floorShift x₁
  have hx₁'_norm : ‖x₁'‖ ≤ Real.sqrt d := norm_sub_floorShift_le x₁
  have hx₁'_mem : (t₁, x₁') ∈ K := ⟨ht₁, by
    rw [mem_closedBall, dist_zero_right]
    linarith⟩
  have hdiff_eq : x₁' - x₂' = x₁ - x₂ := by dsimp [x₁', x₂']; abel
  have hx₂'_norm : ‖x₂'‖ ≤ Real.sqrt d + 1 := by
    have hdiff_eq' : x₂' - x₁' = x₂ - x₁ := by dsimp [x₁', x₂']; abel
    calc ‖x₂'‖ = ‖x₁' + (x₂ - x₁)‖ := by rw [← hdiff_eq', add_sub_cancel]
      _ ≤ ‖x₁'‖ + ‖x₂ - x₁‖ := norm_add_le _ _
      _ = ‖x₁'‖ + ‖x₁ - x₂‖ := by rw [norm_sub_rev x₂ x₁]
      _ ≤ Real.sqrt d + 1 := add_le_add hx₁'_norm (hxy.le.trans (min_le_right _ _))
  have hx₂'_mem : (t₂, x₂') ∈ K := ⟨ht₂, by simpa [mem_closedBall, dist_zero_right] using hx₂'_norm⟩
  have hdist : dist (t₁, x₁') (t₂, x₂') < ρ₀ := by
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, hdiff_eq]
    exact max_lt (hts.trans_le (min_le_left _ _)) (hxy.trans_le (min_le_left _ _))
  have hu₁ : u (t₁, x₁') = u (t₁, x₁) := apply_sub_floorShift (hu_per t₁ ht₁) x₁
  have hu₂ : u (t₂, x₂') = u (t₂, x₂) := apply_sub_latticeOf (hu_per t₂ ht₂) x₂ _
  have hres := huc_ρ (t₁, x₁') hx₁'_mem (t₂, x₂') hx₂'_mem hdist
  rw [Real.dist_eq, hu₁, hu₂] at hres
  exact hres

/-- A `C²` Hamiltonian `H x p` that is `ℤ^d`-periodic in `x` is uniformly Lipschitz in `x` on
every closed ball of momenta `‖p‖ ≤ R`. -/
theorem exists_spatial_lip_H_on_ball {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cd : ContDiff ℝ 2 (Function.uncurry H))
    (hH_per : ∀ p : EuclideanSpace ℝ (Fin d), AnalysisBase.Domains.IsPeriodic (fun x => H x p))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ L_H : ℝ, 0 ≤ L_H ∧
      ∀ p : EuclideanSpace ℝ (Fin d), ‖p‖ ≤ R → ∀ x y : EuclideanSpace ℝ (Fin d), |H x p - H y p| ≤
          L_H * ‖x - y‖ := by
  have hH1 : ContDiff ℝ 1 (Function.uncurry H) := hH_cd.of_le (by norm_num)
  have hH_diff : Differentiable ℝ (Function.uncurry H) := hH1.differentiable (by norm_num)
  have hfd_cont : Continuous (fderiv ℝ (Function.uncurry H)) :=
    hH1.continuous_fderiv (by norm_num)
  let inlMap := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ ‖(fderiv ℝ (Function.uncurry H) q).comp inlMap‖
  have hg_cont : Continuous g :=
    (hfd_cont.clm_comp (continuous_const (y := inlMap))).norm
  let K : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d) ×ˢ closedBall
      (0 : EuclideanSpace ℝ (Fin d)) R
  have hK_cpt : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK_cpt.exists_bound_of_continuousOn hg_cont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun p hp x y ↦ ?_⟩
  have hfd_per : ∀ (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      fderiv ℝ (Function.uncurry H) (q + (latticeOf k, 0)) = fderiv ℝ (Function.uncurry H) q :=
    fun q k ↦ by
    have hfd := fderiv_comp_add_right (𝕜 := ℝ) (f := Function.uncurry H) (latticeOf k, 0) (x := q)
    have heq : (fun w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Function.uncurry H (w + (latticeOf k, 0))) =
        Function.uncurry H :=
      funext fun w ↦ by
        show H (w.1 + latticeOf k) (w.2 + 0) = H w.1 w.2
        rw [add_zero]
        exact hH_per w.2 k w.1
    rw [← hfd, heq]
  have hHp_hasFDeriv : ∀ z : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ H w p)
      ((fderiv ℝ (Function.uncurry H) (z, p)).comp inlMap) z := fun z ↦ by
    have hinl : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ (w, p)) inlMap z :=
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const p z)).congr_fderiv
        (by ext v <;> simp [inlMap])
    exact (hH_diff (z, p)).hasFDerivAt.comp z hinl
  have hfd_le : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦ H w p) z‖ ≤ max C 0 := fun z ↦ by
    rw [(hHp_hasFDeriv z).fderiv]
    have hper_eq : fderiv ℝ (Function.uncurry H) (z - floorShift z, p) =
        fderiv ℝ (Function.uncurry H) (z, p) := by
      have h := hfd_per (z - floorShift z, p) (fun i ↦ ⌊z i⌋)
      have hz : (z - floorShift z, p) + (latticeOf (fun i ↦ ⌊z i⌋), (0 : EuclideanSpace ℝ (Fin d)))
          = (z, p) := by
        ext
        · simp [floorShift]
        · simp
      rw [hz] at h
      exact h.symm
    have hmem : (z - floorShift z, p) ∈ K :=
      ⟨by simpa [mem_closedBall, dist_zero_right] using norm_sub_floorShift_le z,
        by simpa [mem_closedBall, dist_zero_right] using hp⟩
    have hle := hC _ hmem
    dsimp only [g] at hle
    rw [hper_eq, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hle
    exact hle.trans (le_max_left _ _)
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hHp_hasFDeriv z).differentiableAt) (fun z _ ↦ hfd_le z)
    (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using hmv

/-! ### Test functions of the doubling of variables -/

/-- The test function `c + (|x - y₀|² + (t - s₀)²) / (2α) + γ t + μ / (T - t)` touching a
subsolution from above. It is smooth where `t ≠ T`. -/
def subTest (c α γ μ T s₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  c + (1 / (2 * α)) * (‖q.2 - y₀‖ ^ 2 + (q.1 - s₀) ^ 2) + γ * q.1 + μ / (T - q.1)

/-- The test function `c - (|x₀ - y|² + (t₀ - s)²) / (2α) - μ / (T - s)` touching a
supersolution from below. It is smooth where `s ≠ T`. -/
def supTest (c α μ T t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ
    :=
  c - (1 / (2 * α)) * (‖x₀ - q.2‖ ^ 2 + (t₀ - q.1) ^ 2) - μ / (T - q.1)

/-- `subTest` is smooth on `(0, T) × ℝ^d`. -/
theorem contDiffOn_subTest (c α γ μ T s₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) :
    ContDiffOn ℝ ∞ (subTest c α γ μ T s₀ y₀) (Ioo 0 T ×ˢ univ) := by
  show ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ c + (1 / (2 * α)) *
      (‖q.2 - y₀‖ ^ 2 + (q.1 - s₀) ^ 2) +
    γ * q.1 + μ / (T - q.1)) (Ioo 0 T ×ˢ univ)
  have hne : ∀ q ∈ Ioo 0 T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))), T - q.1 ≠ 0 :=
    fun q hq ↦ (sub_pos.mpr hq.1.2).ne'
  have hnorm : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖q.2 - y₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const)
  have htime : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (q.1 - s₀) ^ 2) :=
    (contDiff_fst.sub contDiff_const).pow 2
  have hquad : ContDiff ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (1 / (2 * α)) * (‖q.2 - y₀‖ ^ 2 + (q.1 - s₀) ^ 2)) :=
    contDiff_const.mul (hnorm.add htime)
  have hlin : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ γ * q.1) :=
      contDiff_const.mul contDiff_fst
  have hbar : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ μ / (T - q.1))
      (Ioo 0 T ×ˢ univ) :=
    contDiffOn_const.div (contDiff_const.sub contDiff_fst).contDiffOn hne
  exact ((contDiff_const.add hquad).add hlin).contDiffOn.add hbar

/-- `supTest` is smooth on `(0, T) × ℝ^d`. -/
theorem contDiffOn_supTest (c α μ T t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ContDiffOn ℝ ∞ (supTest c α μ T t₀ x₀) (Ioo 0 T ×ˢ univ) := by
  show ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ c - (1 / (2 * α)) *
      (‖x₀ - q.2‖ ^ 2 + (t₀ - q.1) ^ 2) -
    μ / (T - q.1)) (Ioo 0 T ×ˢ univ)
  have hne : ∀ q ∈ Ioo 0 T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))), T - q.1 ≠ 0 :=
    fun q hq ↦ (sub_pos.mpr hq.1.2).ne'
  have hnorm : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖x₀ - q.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_snd)
  have htime : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (t₀ - q.1) ^ 2) :=
    (contDiff_const.sub contDiff_fst).pow 2
  have hquad : ContDiff ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (1 / (2 * α)) * (‖x₀ - q.2‖ ^ 2 + (t₀ - q.1) ^ 2)) :=
    contDiff_const.mul (hnorm.add htime)
  have hbar : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ μ / (T - q.1))
      (Ioo 0 T ×ˢ univ) :=
    contDiffOn_const.div (contDiff_const.sub contDiff_fst).contDiffOn hne
  exact ((contDiff_const.sub hquad).contDiffOn).sub hbar

/-- The derivative of `μ / (T - t)` at `t₀ ≠ T`, as a function on space-time. -/
theorem hasFDerivAt_inv_sub (μ T : ℝ) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (hT : T - t₀ ≠ 0) :
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ μ / (T - q.1))
      ((μ / (T - t₀) ^ 2) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) (t₀, x₀) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ T - t) (-1) t₀ :=
    ((hasDerivAt_id t₀).const_sub T).congr_deriv (by ring)
  have hd : HasDerivAt (fun t : ℝ ↦ μ / (T - t)) (μ / (T - t₀) ^ 2) t₀ :=
    ((hasDerivAt_const t₀ μ).div hlin hT).congr_deriv (by ring)
  have hfst : HasFDerivAt (Prod.fst : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) (t₀, x₀) :=
    hasFDerivAt_fst
  exact HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ ↦ μ / (T - t))
    (f := (Prod.fst : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)) (t₀, x₀) hd hfst

/-- The derivatives of `subTest` at `(t₀, x₀)` with `t₀ ≠ T`: the time derivative and the
spatial gradient `(x₀ - y₀) / α`, as the functional `⟪·, (x₀ - y₀) / α⟫`. -/
theorem subTest_fderiv (c α γ μ T s₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hα : α ≠ 0)
    (hT : T - t₀ ≠ 0) :
    fderiv ℝ (subTest c α γ μ T s₀ y₀) (t₀, x₀) (1, 0) =
        (t₀ - s₀) / α + γ + μ / (T - t₀) ^ 2 ∧
      (fderiv ℝ (subTest c α γ μ T s₀ y₀) (t₀, x₀)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) =
        innerSL ℝ ((1 / α) • (x₀ - y₀)) := by
  let z₀ : ℝ × EuclideanSpace ℝ (Fin d) := (t₀, x₀)
  let fstL := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))
  let sndL := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have hd_x : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖p.2 - y₀‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (x₀ - y₀)).comp sndL)) z₀ := by
    have hsub : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2 - y₀) sndL z₀ :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d)) (p := z₀)).sub
        (hasFDerivAt_const y₀ z₀) |>.congr_fderiv (by simp [sndL])
    exact hsub.norm_sq.congr_fderiv (by ext <;> simp [z₀, sndL, two_smul])
  have hd_t : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (p.1 - s₀) ^ 2)
      ((2 * (t₀ - s₀)) • fstL) z₀ := by
    have hsub : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.1 - s₀) fstL z₀ :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d)) (p := z₀)).sub
        (hasFDerivAt_const s₀ z₀) |>.congr_fderiv (by simp [fstL])
    have hpow := (hasDerivAt_pow 2 (t₀ - s₀)).comp_hasFDerivAt z₀ hsub
    exact hpow.congr_fderiv (by ext <;> simp [fstL])
  have hd_lin : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ γ * p.1) (γ • fstL) z₀ :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d)) (p := z₀)).const_mul γ
  have hd_bar := hasFDerivAt_inv_sub μ T t₀ x₀ hT
  have hd_all : HasFDerivAt (subTest c α γ μ T s₀ y₀) _ z₀ :=
    (((hasFDerivAt_const c z₀).add ((hd_x.add hd_t).const_mul (1 / (2 * α)))).add hd_lin).add
      hd_bar
  refine ⟨?_, ?_⟩
  · rw [hd_all.fderiv]
    simp [fstL, sndL] <;> (try field_simp) <;> ring
  · rw [hd_all.fderiv]
    ext v
    simp [fstL, sndL, real_inner_smul_left] <;> (try field_simp) <;> ring

/-- The derivatives of `supTest` at `(s₀, y₀)` with `s₀ ≠ T`. -/
theorem supTest_fderiv (c α μ T t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (s₀ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) (hα : α ≠ 0)
    (hT : T - s₀ ≠ 0) :
    fderiv ℝ (supTest c α μ T t₀ x₀) (s₀, y₀) (1, 0) =
        (t₀ - s₀) / α - μ / (T - s₀) ^ 2 ∧
      (fderiv ℝ (supTest c α μ T t₀ x₀) (s₀, y₀)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) =
        innerSL ℝ ((1 / α) • (x₀ - y₀)) := by
  let z₀ : ℝ × EuclideanSpace ℝ (Fin d) := (s₀, y₀)
  let fstL := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))
  let sndL := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have hd_x : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖x₀ - p.2‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (x₀ - y₀)).comp (-sndL))) z₀ := by
    have hsub : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ x₀ - p.2) (-sndL) z₀ :=
      (hasFDerivAt_const x₀ z₀).sub
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d)) (p := z₀))
            |>.congr_fderiv (by simp [sndL])
    exact hsub.norm_sq.congr_fderiv (by ext <;> simp [z₀, sndL, two_smul])
  have hd_t : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (t₀ - p.1) ^ 2)
      ((2 * (t₀ - s₀)) • (-fstL)) z₀ := by
    have hsub : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ t₀ - p.1) (-fstL) z₀ :=
      (hasFDerivAt_const t₀ z₀).sub
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d)) (p := z₀))
            |>.congr_fderiv (by simp [fstL])
    have hpow := (hasDerivAt_pow 2 (t₀ - s₀)).comp_hasFDerivAt z₀ hsub
    exact hpow.congr_fderiv (by ext <;> simp [fstL])
  have hd_bar := hasFDerivAt_inv_sub μ T s₀ y₀ hT
  have hd_all : HasFDerivAt (supTest c α μ T t₀ x₀) _ z₀ :=
    ((hasFDerivAt_const c z₀).sub ((hd_x.add hd_t).const_mul (1 / (2 * α)))).sub hd_bar
  refine ⟨?_, ?_⟩
  · rw [hd_all.fderiv]
    simp [fstL, sndL] <;> (try field_simp) <;> ring
  · rw [hd_all.fderiv]
    ext v
    simp [fstL, sndL, real_inner_smul_left] <;> (try field_simp) <;> ring

end PDEBase.HamiltonJacobi.PeriodicComparison

end
