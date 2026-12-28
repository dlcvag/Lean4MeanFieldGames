/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.FrechetTouching
import PDEBase.Spec.HamiltonJacobi.StaticViscosity
import PDEBase.HamiltonJacobi.StaticViscosity
import AnalysisBase.Convex.SupergradientLipschitz

/-!
# Lipschitz Regularity of Bounded Solutions of Coercive Static Equations

This file formalizes Lemma 1.32 (`lemma upper gradient bound implies Lipschitz - u bounded`,
`chapter1-HJ.tex`, lines 1602–1606; proof lines 1608–1629) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, under the coercivity assumption
`\eqref{con:H-coercive}` (lines 1506–1511).

We first establish the uniform bound `|u(x)| ≤ sup_y |H(y, 0)|` (Tran Exercise `exe:u-bounded`,
invoked at line 1609), deduce the uniform supergradient bound `‖p‖ ≤ C₁` for all `p ∈ D⁺u(x)`
from coercivity, and conclude `LipschitzWith C₁ u` via Lemma 1.33
(`AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le`).

## Main declarations

* `PDEBase.HamiltonJacobi.IsCoerciveStaticHamiltonian`: Tran's coercivity assumption
  `\eqref{con:H-coercive}` (`chapter1-HJ.tex`, lines 1506–1511).
* `PDEBase.HamiltonJacobi.IsCoerciveStaticHamiltonian.exists_norm_le_of_le`: sublevel sets
  `H(x, p) ≤ M` have uniformly bounded momentum `‖p‖ ≤ C₁`.
* `PDEBase.HamiltonJacobi.staticViscosity_abs_le_sup_zero`: uniform bound `|u(x)| ≤ sup_y |H(y, 0)|`
  for bounded continuous static viscosity solutions (Tran Exercise `exe:u-bounded`).
* `PDEBase.HamiltonJacobi.staticViscosity_lipschitzWith_of_coercive`,
  `PDEBase.HamiltonJacobi.staticViscosity_lipschitz_of_coercive`: Lemma 1.32.
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Coercivity assumption -/

/-- For a coercive static Hamiltonian `H` and any `M : ℝ`, there exists `C₁ : ℝ≥0` such that
`H x p ≤ M → ‖p‖ ≤ C₁` for all `x, p ∈ ℝⁿ` (Tran, `chapter1-HJ.tex`, lines 1514–1517). -/
theorem IsCoerciveStaticHamiltonian.exists_norm_le_of_le {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H) (M : ℝ) :
    ∃ C₁ : ℝ≥0, ∀ x p, H x p ≤ M → ‖p‖ ≤ (C₁ : ℝ) := by
  have hmem : {p : EuclideanSpace ℝ (Fin n) | M + 1 ≤ ⨅ x, H x p} ∈
      Bornology.cobounded (EuclideanSpace ℝ (Fin n)) :=
    hH.coercive (Ici_mem_atTop (M + 1))
  have hbdd : Bornology.IsBounded {p : EuclideanSpace ℝ (Fin n) | M + 1 ≤ ⨅ x, H x p}ᶜ :=
    Bornology.isBounded_compl_iff.mpr hmem
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  refine ⟨⟨max R 0, le_max_right R 0⟩, fun x p hle => ?_⟩
  have hrange_bdd : BddBelow (Set.range fun y : EuclideanSpace ℝ (Fin n) => H y p) := by
    obtain ⟨B, hB⟩ := (hH.bdd_ball (‖p‖ + 1) (by positivity)).subset_closedBall (0 : ℝ)
    refine ⟨-B, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hp_mem : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (‖p‖ + 1) := by
      rw [mem_ball_zero_iff]; linarith
    have hmem_B : H y p ∈ closedBall (0 : ℝ) B :=
      hB ⟨(y, p), ⟨trivial, hp_mem⟩, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem_B
    exact (abs_le.mp hmem_B).1
  have hinf_le : (⨅ y : EuclideanSpace ℝ (Fin n), H y p) ≤ H x p := ciInf_le hrange_bdd x
  have hp_compl : p ∈ {q : EuclideanSpace ℝ (Fin n) | M + 1 ≤ ⨅ y, H y q}ᶜ := by
    change ¬ (M + 1 ≤ ⨅ y, H y p)
    linarith
  have hp_ball := hR hp_compl
  rw [mem_closedBall_zero_iff] at hp_ball
  exact hp_ball.trans (le_max_left R 0)

/-! ### Helper lemmas for the uniform bound -/

private lemma hasFDerivAt_mul_norm_sq {n : ℕ} (c : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => c * ‖x‖ ^ 2)
      (innerSL ℝ ((2 * c) • x₀)) x₀ := by
  have hsq := (hasFDerivAt_id x₀).norm_sq.const_mul c
  refine hsq.congr_fderiv ?_
  ext w
  simp [two_smul]
  ring

private lemma exists_global_max_sub_quad {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {M ε : ℝ}
    (hM : 0 < M) (hε : 0 < ε) (hu_cont : Continuous u) (hu_bdd : ∀ y, |u y| ≤ M) :
    ∃ yε : EuclideanSpace ℝ (Fin n), ∀ y, u y - ε * ‖y‖ ^ 2 ≤ u yε - ε * ‖yε‖ ^ 2 := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y => u y - ε * ‖y‖ ^ 2
  have hf_cont : Continuous f := hu_cont.sub (continuous_const.mul (continuous_norm.pow 2))
  let R : ℝ := Real.sqrt ((2 * M + 1) / ε) + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨yε, _, hyε_max⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMaxOn
    ⟨0, mem_closedBall_self hR_pos.le⟩ hf_cont.continuousOn
  refine ⟨yε, fun y => ?_⟩
  by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  · exact hyε_max hy
  · have h0_le : f 0 ≤ f yε := hyε_max (mem_closedBall_self hR_pos.le)
    have hR_lt : R < ‖y‖ := by
      rw [mem_closedBall_zero_iff, not_le] at hy
      exact hy
    have hR_sq : (2 * M + 1) / ε ≤ R ^ 2 := by
      have hsqrt_le : Real.sqrt ((2 * M + 1) / ε) ≤ R := by dsimp [R]; linarith
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt_le
      rw [Real.mul_self_sqrt (by positivity)] at hsq
      linarith
    have hpen : 2 * M + 1 ≤ ε * ‖y‖ ^ 2 := by
      have h1 : (2 * M + 1) / ε ≤ ‖y‖ ^ 2 := hR_sq.trans (by nlinarith)
      have h2 := mul_le_mul_of_nonneg_left h1 hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at h2
    have hu_y := (abs_le.mp (hu_bdd y)).2
    have hu_0 := (abs_le.mp (hu_bdd 0)).1
    have hf_le_0 : f y ≤ f 0 := by
      dsimp only [f]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero]
      linarith
    exact hf_le_0.trans h0_le

/-! ### Uniform bound `|u| ≤ sup_y |H(y, 0)|` (Exercise `exe:u-bounded`) -/

/-- **Uniform bound on bounded continuous static viscosity solutions** (Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, Exercise `exe:u-bounded`, invoked in Lemma 1.32 at
`chapter1-HJ.tex`, line 1609):

Under `IsCoerciveStaticHamiltonian H`, any bounded continuous static viscosity solution `u` of
`u + H(x, Du) = 0` on `ℝⁿ` satisfies `|u(x)| ≤ ⨆ y, |H y 0|` for all `x ∈ ℝⁿ`. -/
theorem staticViscosity_abs_le_sup_zero {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu_cont : Continuous u)
    (hu_sol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u) :
    ∀ x : EuclideanSpace ℝ (Fin n), |u x| ≤ ⨆ y : EuclideanSpace ℝ (Fin n), |H y 0| := by
  let C₀ : ℝ := ⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|
  have hC₀_bdd : BddAbove (Set.range fun y : EuclideanSpace ℝ (Fin n) => |H y 0|) := by
    obtain ⟨B, hB⟩ := (hH.bdd_ball 1 one_pos).subset_closedBall (0 : ℝ)
    refine ⟨B, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hmem : H y 0 ∈ closedBall (0 : ℝ) B :=
      hB ⟨(y, 0), ⟨trivial, mem_ball_self one_pos⟩, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
    exact hmem
  have hH0_le : ∀ y, |H y 0| ≤ C₀ := fun y => le_ciSup hC₀_bdd y
  obtain ⟨Mu, hMu⟩ := hu_bdd.subset_closedBall (0 : ℝ)
  obtain ⟨M, hM_pos, hu_le_M⟩ : ∃ M : ℝ, 0 < M ∧ ∀ y, |u y| ≤ M := by
    refine ⟨max Mu 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun y => ?_⟩
    have hy : u y ∈ closedBall (0 : ℝ) Mu := hMu ⟨y, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hy
    exact hy.trans (le_max_left _ _)
  intro x
  rw [abs_le]
  constructor
  · -- Lower bound: -C₀ ≤ u x via supersolution test on u(y) + ε‖y‖²
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp (hH.uc_ball 1 one_pos) (η / 2)
      (half_pos hη)
    let m : ℝ := min δ 1
    have hm_pos : 0 < m := lt_min hδ_pos one_pos
    obtain ⟨ε, hε_pos, hε_x, hε_p⟩ :
        ∃ ε : ℝ, 0 < ε ∧ ε * ‖x‖ ^ 2 ≤ η / 2 ∧ 2 * Real.sqrt (2 * M * ε) < m := by
      let ε₁ : ℝ := (η / 2) / (‖x‖ ^ 2 + 1)
      let ε₂ : ℝ := m ^ 2 / (16 * M)
      refine ⟨min ε₁ ε₂, lt_min (by positivity) (by positivity), ?_, ?_⟩
      · have hle : min ε₁ ε₂ ≤ ε₁ := min_le_left _ _
        have h1 : min ε₁ ε₂ * (‖x‖ ^ 2 + 1) ≤ η / 2 := by
          have := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ ‖x‖ ^ 2 + 1)
          dsimp only [ε₁] at this
          rwa [div_mul_cancel₀ _ (by positivity : (‖x‖ ^ 2 + 1 : ℝ) ≠ 0)] at this
        have hnn : 0 ≤ min ε₁ ε₂ := (lt_min (by positivity) (by positivity)).le
        nlinarith
      · have hle : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _
        have h1 : 2 * M * min ε₁ ε₂ ≤ m ^ 2 / 8 := by
          have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * M)
          dsimp only [ε₂] at this
          have hsimp : 2 * M * (m ^ 2 / (16 * M)) = m ^ 2 / 8 := by
            field_simp [hM_pos.ne']
            ring
          linarith
        have hsq : (2 * Real.sqrt (2 * M * min ε₁ ε₂)) ^ 2 < m ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          nlinarith
        nlinarith [Real.sqrt_nonneg (2 * M * min ε₁ ε₂)]
    -- Minimize u(y) + ε‖y‖² by maximizing (-u)(y) - ε‖y‖²
    obtain ⟨yε, hyε_max⟩ := exists_global_max_sub_quad hM_pos hε_pos hu_cont.neg
      (fun y => by simpa using hu_le_M y)
    have hyε_min : ∀ y, u yε + ε * ‖yε‖ ^ 2 ≤ u y + ε * ‖y‖ ^ 2 := fun y => by
      have h := hyε_max y
      simp only [Pi.neg_apply] at h
      linarith
    have hnorm_yε : ‖-(2 * ε) • yε‖ < m := by
      have h0 := hyε_min 0
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero] at h0
      have h1 : ε * ‖yε‖ ^ 2 ≤ 2 * M := by
        have := (abs_le.mp (hu_le_M yε)).1
        have := (abs_le.mp (hu_le_M 0)).2
        linarith
      have h2 : (2 * ε * ‖yε‖) ^ 2 ≤ (2 * Real.sqrt (2 * M * ε)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith
      have h3 : 2 * ε * ‖yε‖ ≤ 2 * Real.sqrt (2 * M * ε) := by
        nlinarith [norm_nonneg yε, Real.sqrt_nonneg (2 * M * ε)]
      have h4 : ‖-(2 * ε) • yε‖ = 2 * ε * ‖yε‖ := by
        rw [neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have hsub_mem : -(2 * ε) • yε ∈ AnalysisBase.Convex.frechetSubdiff u yε := by
      have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => (-ε) * ‖y‖ ^ 2)
          (innerSL ℝ (-(2 * ε) • yε)) yε := by
        have h := hasFDerivAt_mul_norm_sq (-ε) yε
        simpa [mul_neg, neg_smul] using h
      refine AnalysisBase.Convex.mem_frechetSubdiff_of_hasFDerivAt_isMin hfd fun y => ?_
      have h := hyε_min y
      linarith
    have hsup_ineq : 0 ≤ u yε + H yε (-(2 * ε) • yε) := hu_sol.2.nonneg trivial hsub_mem
    have hH_close : |H yε (-(2 * ε) • yε) - H yε 0| < η / 2 := by
      have hm1 : -(2 * ε) • yε ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [mem_ball_zero_iff]
        exact lt_of_lt_of_le hnorm_yε (min_le_right _ _)
      have hdist : dist (yε, -(2 * ε) • yε) (yε, (0 : EuclideanSpace ℝ (Fin n))) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right]
        exact lt_of_lt_of_le hnorm_yε (min_le_left _ _)
      have h := hδ (yε, -(2 * ε) • yε) ⟨trivial, hm1⟩ (yε, 0) ⟨trivial, mem_ball_self one_pos⟩
        hdist
      simpa [Real.dist_eq] using h
    have hx_le := hyε_min x
    have hH0 := (abs_le.mp (hH0_le yε)).2
    have hclose := (abs_lt.mp hH_close).2
    have hnn : 0 ≤ ε * ‖yε‖ ^ 2 := by positivity
    linarith
  · -- Upper bound: u x ≤ C₀ via subsolution test on u(y) - ε‖y‖²
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp (hH.uc_ball 1 one_pos) (η / 2)
      (half_pos hη)
    let m : ℝ := min δ 1
    have hm_pos : 0 < m := lt_min hδ_pos one_pos
    obtain ⟨ε, hε_pos, hε_x, hε_p⟩ :
        ∃ ε : ℝ, 0 < ε ∧ ε * ‖x‖ ^ 2 ≤ η / 2 ∧ 2 * Real.sqrt (2 * M * ε) < m := by
      let ε₁ : ℝ := (η / 2) / (‖x‖ ^ 2 + 1)
      let ε₂ : ℝ := m ^ 2 / (16 * M)
      refine ⟨min ε₁ ε₂, lt_min (by positivity) (by positivity), ?_, ?_⟩
      · have hle : min ε₁ ε₂ ≤ ε₁ := min_le_left _ _
        have h1 : min ε₁ ε₂ * (‖x‖ ^ 2 + 1) ≤ η / 2 := by
          have := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ ‖x‖ ^ 2 + 1)
          dsimp only [ε₁] at this
          rwa [div_mul_cancel₀ _ (by positivity : (‖x‖ ^ 2 + 1 : ℝ) ≠ 0)] at this
        have hnn : 0 ≤ min ε₁ ε₂ := (lt_min (by positivity) (by positivity)).le
        nlinarith
      · have hle : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _
        have h1 : 2 * M * min ε₁ ε₂ ≤ m ^ 2 / 8 := by
          have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * M)
          dsimp only [ε₂] at this
          have hsimp : 2 * M * (m ^ 2 / (16 * M)) = m ^ 2 / 8 := by
            field_simp [hM_pos.ne']
            ring
          linarith
        have hsq : (2 * Real.sqrt (2 * M * min ε₁ ε₂)) ^ 2 < m ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          nlinarith
        nlinarith [Real.sqrt_nonneg (2 * M * min ε₁ ε₂)]
    obtain ⟨yε, hyε_max⟩ := exists_global_max_sub_quad hM_pos hε_pos hu_cont hu_le_M
    have hnorm_yε : ‖(2 * ε) • yε‖ < m := by
      have h0 := hyε_max 0
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero] at h0
      have h1 : ε * ‖yε‖ ^ 2 ≤ 2 * M := by
        have := (abs_le.mp (hu_le_M yε)).2
        have := (abs_le.mp (hu_le_M 0)).1
        linarith
      have h2 : (2 * ε * ‖yε‖) ^ 2 ≤ (2 * Real.sqrt (2 * M * ε)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith
      have h3 : 2 * ε * ‖yε‖ ≤ 2 * Real.sqrt (2 * M * ε) := by
        nlinarith [norm_nonneg yε, Real.sqrt_nonneg (2 * M * ε)]
      have h4 : ‖(2 * ε) • yε‖ = 2 * ε * ‖yε‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have hsup_mem : (2 * ε) • yε ∈ AnalysisBase.Convex.frechetSuperdiff u yε :=
      AnalysisBase.Convex.mem_frechetSuperdiff_of_hasFDerivAt_isMax
        (hasFDerivAt_mul_norm_sq ε yε) hyε_max
    have hsub_ineq : u yε + H yε ((2 * ε) • yε) ≤ 0 := hu_sol.1.le_zero trivial hsup_mem
    have hH_close : |H yε ((2 * ε) • yε) - H yε 0| < η / 2 := by
      have hm1 : (2 * ε) • yε ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [mem_ball_zero_iff]
        exact lt_of_lt_of_le hnorm_yε (min_le_right _ _)
      have hdist : dist (yε, (2 * ε) • yε) (yε, (0 : EuclideanSpace ℝ (Fin n))) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right]
        exact lt_of_lt_of_le hnorm_yε (min_le_left _ _)
      have h := hδ (yε, (2 * ε) • yε) ⟨trivial, hm1⟩ (yε, 0) ⟨trivial, mem_ball_self one_pos⟩
        hdist
      simpa [Real.dist_eq] using h
    have hx_le := hyε_max x
    have hH0 := (abs_le.mp (hH0_le yε)).1
    have hclose := (abs_lt.mp hH_close).1
    have hnn : 0 ≤ ε * ‖yε‖ ^ 2 := by positivity
    linarith

/-! ### Lemma 1.32: Bounded solutions of coercive static equations are Lipschitz -/

/-- **Lemma 1.32 (Explicit Lipschitz constant)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `lemma upper gradient bound implies Lipschitz - u bounded`,
`chapter1-HJ.tex`, lines 1602–1606; proof lines 1608–1629):

Under `IsCoerciveStaticHamiltonian H`, if `C₁ : ℝ≥0` bounds the sublevel set
`H x p ≤ ⨆ y, |H y 0|` (i.e., `‖p‖ ≤ C₁` whenever `H x p ≤ ⨆ y, |H y 0|`), then any bounded
continuous static viscosity solution `u` of `u + H(x, Du) = 0` on `ℝⁿ` is globally Lipschitz with
constant `C₁`. -/
theorem staticViscosity_lipschitzWith_of_coercive {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    {C₁ : ℝ≥0}
    (hC₁ : ∀ x p, H x p ≤ (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) → ‖p‖ ≤ (C₁ : ℝ))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu_cont : Continuous u)
    (hu_sol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u) :
    LipschitzWith C₁ u := by
  have habs := staticViscosity_abs_le_sup_zero hH hu_bdd hu_cont hu_sol
  refine AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le hu_cont
    fun x p hp => ?_
  have hsub : u x + H x p ≤ 0 := hu_sol.1.le_zero trivial hp
  have hlb : -(⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) ≤ u x := (abs_le.mp (habs x)).1
  exact hC₁ x p (by linarith)

/-- **Lemma 1.32 (Bounded solutions of a coercive static equation are Lipschitz)** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, label
`lemma upper gradient bound implies Lipschitz - u bounded`, `chapter1-HJ.tex`, lines 1602–1606;
proof lines 1608–1629):

Under `IsCoerciveStaticHamiltonian H`, every bounded continuous (in particular, bounded uniformly
continuous) static viscosity solution `u` of `u + H(x, Du) = 0` on `ℝⁿ` is globally Lipschitz,
with a Lipschitz constant `C₁ : ℝ≥0` determined by the coercivity of `H` on the sublevel set
`H x p ≤ ⨆ y, |H y 0|`. -/
theorem staticViscosity_lipschitz_of_coercive {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu_cont : Continuous u)
    (hu_sol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u) :
    ∃ C₁ : ℝ≥0,
      (∀ x p, H x p ≤ (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) → ‖p‖ ≤ (C₁ : ℝ)) ∧
      LipschitzWith C₁ u := by
  obtain ⟨C₁, hC₁⟩ := hH.exists_norm_le_of_le (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|)
  exact ⟨C₁, hC₁, staticViscosity_lipschitzWith_of_coercive hH hC₁ hu_bdd hu_cont hu_sol⟩

end PDEBase.HamiltonJacobi
