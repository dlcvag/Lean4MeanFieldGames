/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.HopfLaxSolution
import PDEBase.Spec.HamiltonJacobi.LagrangianOfHamiltonian

/-!
# Parameter-Dependent Legendre Transform of a Convex Superlinear Hamiltonian

This file formalizes Definition 2.13 (`chapter2-HJ.tex`, lines 488–493), Theorem 2.16
(`chapter2-HJ.tex`, lines 520–527), and Lemma 2.20 (`chapter2-HJ.tex`, lines 711–725; proof at
lines 728–740) from Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*.

## Main definitions

* `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian` (in
  `PDEBase.Spec.HamiltonJacobi.LagrangianOfHamiltonian`): the real-valued Legendre transform in the
  second variable, defined via `AnalysisBase.Convex.conjugate`.

## Main results

* `lagrangianOfHamiltonian_eq_iSup`, `convexOn_lagrangianOfHamiltonian`,
  `superlinear_lagrangianOfHamiltonian`, `lagrangianOfHamiltonian_biconjugate`: Theorem 2.16.
* `lagrangianOfHamiltonian_bounded_on_ball`,
  `lagrangianOfHamiltonian_uniformContinuousOn_ball`: Lemma 2.20, `L ∈ BUC(ℝⁿ × B(0, R))`.
* `lagrangianOfHamiltonian_uniform_superlinear`,
  `lagrangianOfHamiltonian_tendsto_iInf_div_norm`: Lemma 2.20, uniform superlinearity of `L`.
* `lagrangianOfHamiltonian_subdifferential_zero_bounded`,
  `lagrangianOfHamiltonian_subgradient_zero_bounded`: Lemma 2.20, uniform bound on subgradients
  of `L(x, ·)` at `0`.
-/

open Filter Metric Set Topology AnalysisBase.Convex
open scoped RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

private lemma exists_lagrangianOfHamiltonian_maximizer {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ (H x)) (hsup : Superlinear (H x))
    (v : EuclideanSpace ℝ (Fin n)) :
    ∃ p : EuclideanSpace ℝ (Fin n),
      lagrangianOfHamiltonian H x v = inner ℝ p v - H x p ∧
      ∀ w, inner ℝ w v - H x w ≤ inner ℝ p v - H x p := by
  obtain ⟨p, hp⟩ := exists_conjugate_maximizer hconv hsup v
  have hmax : ∀ w, inner ℝ w v - H x w ≤ inner ℝ p v - H x p := fun w => by
    simpa [real_inner_comm] using hp w
  have heq : conjugate (fun w => (H x w : EReal)) (innerSL ℝ v) =
      ((inner ℝ p v - H x p : ℝ) : EReal) := by
    unfold conjugate
    apply le_antisymm
    · refine iSup_le fun w => ?_
      simpa only [innerSL_apply_apply, real_inner_comm, ← EReal.coe_sub, EReal.coe_le_coe_iff] using
        hmax w
    · simpa only [innerSL_apply_apply, real_inner_comm, ← EReal.coe_sub] using
        (le_iSup (fun w => ((innerSL ℝ v) w : EReal) - (H x w : EReal)) p)
  refine ⟨p, ?_, hmax⟩
  unfold lagrangianOfHamiltonian
  rw [heq, EReal.toReal_coe]

private lemma inner_sub_le_lagrangianOfHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ (H x)) (hsup : Superlinear (H x))
    (v p : EuclideanSpace ℝ (Fin n)) :
    inner ℝ p v - H x p ≤ lagrangianOfHamiltonian H x v := by
  obtain ⟨p₀, hp₀_eq, hp₀_max⟩ := exists_lagrangianOfHamiltonian_maximizer hconv hsup v
  rw [hp₀_eq]
  exact hp₀_max p

/-- **Theorem 2.16(i), finiteness and supremum identity** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, `chapter2-HJ.tex`, lines 520–524):
For convex, superlinear `H x`, `lagrangianOfHamiltonian H x v` equals `⨆ p, (⟪p, v⟫ - H x p)`. -/
theorem lagrangianOfHamiltonian_eq_iSup {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ (H x)) (hsup : Superlinear (H x))
    (v : EuclideanSpace ℝ (Fin n)) :
    lagrangianOfHamiltonian H x v = ⨆ p : EuclideanSpace ℝ (Fin n), (inner ℝ p v - H x p) := by
  obtain ⟨p₀, hp₀_eq, hp₀_max⟩ := exists_lagrangianOfHamiltonian_maximizer hconv hsup v
  rw [hp₀_eq]
  apply le_antisymm
  · have hbdd : BddAbove (Set.range fun p : EuclideanSpace ℝ (Fin n) => inner ℝ p v - H x p) :=
      ⟨inner ℝ p₀ v - H x p₀, by rintro _ ⟨p, rfl⟩; exact hp₀_max p⟩
    exact le_ciSup hbdd p₀
  · exact ciSup_le hp₀_max

/-- **Theorem 2.16(i), convexity** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 520–524):
For convex, superlinear `H x`, `v ↦ lagrangianOfHamiltonian H x v` is convex on `ℝⁿ`. -/
theorem convexOn_lagrangianOfHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ (H x)) (hsup : Superlinear (H x)) :
    ConvexOn ℝ Set.univ (lagrangianOfHamiltonian H x) :=
  convexOn_conjugate_of_superlinear hconv hsup

/-- **Theorem 2.16(i), superlinearity** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 520–524):
For convex, superlinear `H x`, `v ↦ lagrangianOfHamiltonian H x v` is superlinear. -/
theorem superlinear_lagrangianOfHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ (H x)) (hsup : Superlinear (H x)) :
    Superlinear (lagrangianOfHamiltonian H x) :=
  superlinear_conjugate hconv hsup

/-- **Theorem 2.16(ii), biconjugation** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 520–526):
For convex, superlinear `H x`, the double Legendre transform recovers `H x`. -/
theorem lagrangianOfHamiltonian_biconjugate {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ (H x)) (hsup : Superlinear (H x))
    (p : EuclideanSpace ℝ (Fin n)) :
    lagrangianOfHamiltonian (lagrangianOfHamiltonian H) x p = H x p := by
  unfold lagrangianOfHamiltonian
  rw [biconjugate_eq_of_superlinear hconv hsup p, EReal.toReal_coe]

private lemma superlinear_of_uniform_superlinear {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    (x : EuclideanSpace ℝ (Fin n)) :
    Superlinear (H x) := by
  rw [Superlinear, Filter.tendsto_atTop]
  intro K
  obtain ⟨R, hR⟩ := hH_sup K
  rw [Filter.eventually_comap]
  filter_upwards [Filter.eventually_ge_atTop (max R 1)] with r hr p hp
  subst hp
  have h1 : R ≤ ‖p‖ := (le_max_left R 1).trans hr
  have hpos : 0 < ‖p‖ := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hr)
  rw [le_div_iff₀ hpos]
  exact hR x p h1

private lemma exists_uniform_maximizer_ball {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    {R : ℝ} (_hR : 0 < R) :
    ∃ R' > 0, ∀ x v : EuclideanSpace ℝ (Fin n), ‖v‖ < R →
      ∃ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R',
        lagrangianOfHamiltonian H x v = inner ℝ p v - H x p := by
  obtain ⟨M₀, hM₀⟩ := hH_bdd 1 zero_lt_one
  obtain ⟨R₁, hR₁⟩ := hH_sup (R + 1)
  let R' : ℝ := max R₁ (max 1 (M₀ + 1)) + 1
  have hR'_pos : 0 < R' := by
    have : (1 : ℝ) ≤ max 1 (M₀ + 1) := le_max_left _ _
    have : (1 : ℝ) ≤ max R₁ (max 1 (M₀ + 1)) := le_trans this (le_max_right _ _)
    dsimp only [R']
    linarith
  refine ⟨R', hR'_pos, fun x v hv => ?_⟩
  have hsup_x := superlinear_of_uniform_superlinear hH_sup x
  obtain ⟨p, hp_eq, hp_max⟩ := exists_lagrangianOfHamiltonian_maximizer (hH_conv x) hsup_x v
  refine ⟨p, ?_, hp_eq⟩
  rw [Metric.mem_ball, dist_zero_right]
  by_contra hge
  push Not at hge
  have hp_R1 : R₁ ≤ ‖p‖ := by
    have : R₁ ≤ max R₁ (max 1 (M₀ + 1)) := le_max_left _ _
    dsimp only [R'] at hge
    linarith
  have hp_M0 : M₀ + 1 < ‖p‖ := by
    have : M₀ + 1 ≤ max 1 (M₀ + 1) := le_max_right _ _
    have : M₀ + 1 ≤ max R₁ (max 1 (M₀ + 1)) := le_trans this (le_max_right _ _)
    dsimp only [R'] at hge
    linarith
  have hHp : (R + 1) * ‖p‖ ≤ H x p := hR₁ x p hp_R1
  have hcs : inner ℝ p v ≤ ‖p‖ * ‖v‖ := real_inner_le_norm p v
  have hmul : ‖p‖ * ‖v‖ ≤ ‖p‖ * R := mul_le_mul_of_nonneg_left hv.le (norm_nonneg p)
  have h0_le : inner ℝ (0 : EuclideanSpace ℝ (Fin n)) v - H x 0 ≤ inner ℝ p v - H x p := hp_max 0
  have hH0 : -M₀ ≤ -H x 0 := by
    have := (abs_le.mp (hM₀ x 0 (by simp))).2
    linarith
  simp only [inner_zero_left, zero_sub] at h0_le
  linarith

/-- **Lemma 2.20, boundedness on `ℝⁿ × B(0, R)`** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 711–716):
Under uniform boundedness on `ℝⁿ × B(0, R)`, convexity in `p`, and uniform superlinearity of `H`,
`L = lagrangianOfHamiltonian H` is bounded on `ℝⁿ × B(0, R)` for every `R > 0`. -/
theorem lagrangianOfHamiltonian_bounded_on_ball {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    {R : ℝ} (hR : 0 < R) :
    ∃ M, ∀ x v, ‖v‖ < R → |lagrangianOfHamiltonian H x v| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := hH_bdd 1 zero_lt_one
  obtain ⟨R', hR'_pos, hmax_ball⟩ := exists_uniform_maximizer_ball hH_bdd hH_conv hH_sup hR
  obtain ⟨M', hM'⟩ := hH_bdd R' hR'_pos
  refine ⟨max M₀ (R' * R + M'), fun x v hv => ?_⟩
  obtain ⟨p, hp_mem, hp_eq⟩ := hmax_ball x v hv
  have hp_lt : ‖p‖ < R' := by simpa [Metric.mem_ball, dist_zero_right] using hp_mem
  have hsup_x := superlinear_of_uniform_superlinear hH_sup x
  have hlow : -M₀ ≤ lagrangianOfHamiltonian H x v := by
    have h0 := inner_sub_le_lagrangianOfHamiltonian (hH_conv x) hsup_x v 0
    simp only [inner_zero_left, zero_sub] at h0
    have hH0 := (abs_le.mp (hM₀ x 0 (by simp))).2
    linarith
  have hup : lagrangianOfHamiltonian H x v ≤ R' * R + M' := by
    rw [hp_eq]
    have hcs : inner ℝ p v ≤ ‖p‖ * ‖v‖ := real_inner_le_norm p v
    have hmul : ‖p‖ * ‖v‖ ≤ R' * R :=
      mul_le_mul hp_lt.le hv.le (norm_nonneg v) hR'_pos.le
    have hHp : -H x p ≤ M' := by
      have := (abs_le.mp (hM' x p hp_lt)).1
      linarith
    linarith
  rw [abs_le]
  exact ⟨by linarith [le_max_left M₀ (R' * R + M')],
    by linarith [le_max_right M₀ (R' * R + M')]⟩

/-- **Lemma 2.20, uniform continuity on `ℝⁿ × B(0, R)`** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, `chapter2-HJ.tex`, lines 711–716):
Under `H ∈ BUC(ℝⁿ × B(0, R))` for all `R > 0`, convexity in `p`, and uniform superlinearity of `H`,
`L = lagrangianOfHamiltonian H` is uniformly continuous on `ℝⁿ × B(0, R)` for every `R > 0`. -/
theorem lagrangianOfHamiltonian_uniformContinuousOn_ball {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    {R : ℝ} (hR : 0 < R) :
    UniformContinuousOn (Function.uncurry (lagrangianOfHamiltonian H))
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
  obtain ⟨R', hR'_pos, hmax_ball⟩ := exists_uniform_maximizer_ball hH_bdd hH_conv hH_sup hR
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp (hH_uc R' hR'_pos) (ε / 2)
    (half_pos hε)
  refine ⟨min δ₁ (ε / (2 * R')), lt_min hδ₁_pos (by positivity), ?_⟩
  rintro ⟨x₁, v₁⟩ ⟨_, hv₁⟩ ⟨x₂, v₂⟩ ⟨_, hv₂⟩ hdist
  have hv₁_lt : ‖v₁‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hv₁
  have hv₂_lt : ‖v₂‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hv₂
  have hdx : dist x₁ x₂ < δ₁ :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
  have hdv : ‖v₁ - v₂‖ < ε / (2 * R') := by
    have : dist v₁ v₂ < ε / (2 * R') :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
    rwa [dist_eq_norm] at this
  have hstep : ∀ (a₁ a₂ b₁ b₂ : EuclideanSpace ℝ (Fin n)),
      ‖b₁‖ < R → dist a₁ a₂ < δ₁ → ‖b₁ - b₂‖ < ε / (2 * R') →
      lagrangianOfHamiltonian H a₁ b₁ - lagrangianOfHamiltonian H a₂ b₂ < ε := by
    intro a₁ a₂ b₁ b₂ hb₁ hda hdb
    obtain ⟨p, hp_mem, hp_eq⟩ := hmax_ball a₁ b₁ hb₁
    have hp_lt : ‖p‖ < R' := by simpa [Metric.mem_ball, dist_zero_right] using hp_mem
    have hle : inner ℝ p b₂ - H a₂ p ≤ lagrangianOfHamiltonian H a₂ b₂ :=
      inner_sub_le_lagrangianOfHamiltonian (hH_conv a₂)
        (superlinear_of_uniform_superlinear hH_sup a₂) b₂ p
    have hHdiff : |H a₁ p - H a₂ p| < ε / 2 := by
      have hd : dist (a₁, p) (a₂, p) < δ₁ := by
        simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hda
      have h := hδ₁ (a₁, p) ⟨Set.mem_univ _, hp_mem⟩ (a₂, p) ⟨Set.mem_univ _, hp_mem⟩ hd
      simpa [Real.dist_eq, Function.uncurry] using h
    have hpdiff : inner ℝ p (b₁ - b₂) < ε / 2 := by
      have hcs : inner ℝ p (b₁ - b₂) ≤ ‖p‖ * ‖b₁ - b₂‖ := real_inner_le_norm _ _
      have h1 : ‖p‖ * ‖b₁ - b₂‖ ≤ R' * ‖b₁ - b₂‖ :=
        mul_le_mul_of_nonneg_right hp_lt.le (norm_nonneg _)
      have h2 : R' * ‖b₁ - b₂‖ < R' * (ε / (2 * R')) :=
        mul_lt_mul_of_pos_left hdb hR'_pos
      have h3 : R' * (ε / (2 * R')) = ε / 2 := by field_simp [hR'_pos.ne']
      linarith
    have hsub : inner ℝ p b₁ - inner ℝ p b₂ = inner ℝ p (b₁ - b₂) := (inner_sub_right _ _ _).symm
    have hH2 : H a₂ p - H a₁ p < ε / 2 := by
      have := (abs_lt.mp hHdiff).1
      linarith
    linarith
  have h1 := hstep x₁ x₂ v₁ v₂ hv₁_lt hdx hdv
  have h2 := hstep x₂ x₁ v₂ v₁ hv₂_lt (by rwa [dist_comm]) (by rwa [norm_sub_rev])
  rw [Real.dist_eq]
  dsimp only [Function.uncurry]
  exact abs_lt.mpr ⟨by linarith, h1⟩

/-- **Lemma 2.20, uniform superlinearity** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, line 718):
Under uniform boundedness on `ℝⁿ × B(0, R)`, convexity in `p`, and uniform superlinearity of `H`,
`L = lagrangianOfHamiltonian H` is uniformly superlinear in `v`. -/
theorem lagrangianOfHamiltonian_uniform_superlinear {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    ∀ K : ℝ, ∃ R : ℝ, ∀ x v, R ≤ ‖v‖ → K * ‖v‖ ≤ lagrangianOfHamiltonian H x v := by
  intro K
  let A : ℝ := max K 0 + 1
  have hA_pos : 0 < A := by positivity
  obtain ⟨B, hB⟩ := hH_bdd (A + 1) (by positivity)
  have hB_nonneg : 0 ≤ B :=
    le_trans (abs_nonneg (H 0 0)) (hB 0 0 (by simp only [norm_zero]; positivity))
  refine ⟨max 1 B, fun x v hv => ?_⟩
  have hv1 : 1 ≤ ‖v‖ := (le_max_left 1 B).trans hv
  have hvB : B ≤ ‖v‖ := (le_max_right 1 B).trans hv
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le zero_lt_one hv1
  let p : EuclideanSpace ℝ (Fin n) := (A / ‖v‖) • v
  have hp_norm : ‖p‖ = A := by
    simp only [p, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hA_pos hv_pos)]
    exact div_mul_cancel₀ A hv_pos.ne'
  have hHp : H x p ≤ B := (abs_le.mp (hB x p (by linarith))).2
  have hinner : inner ℝ p v = A * ‖v‖ := by
    simp only [p, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    field_simp [hv_pos.ne']
  have hle := inner_sub_le_lagrangianOfHamiltonian (hH_conv x)
    (superlinear_of_uniform_superlinear hH_sup x) v p
  rw [hinner] at hle
  have hKA : K + 1 ≤ A := by dsimp only [A]; linarith [le_max_left K 0]
  nlinarith

/-- **Lemma 2.20, `iInf` form of uniform superlinearity** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, `chapter2-HJ.tex`, line 718):
`lim_{|v| → ∞} (⨅ x, L(x, v) / ‖v‖) = +∞`. -/
theorem lagrangianOfHamiltonian_tendsto_iInf_div_norm {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    Filter.Tendsto (fun v => ⨅ x, lagrangianOfHamiltonian H x v / ‖v‖)
      (Filter.comap norm Filter.atTop) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro K
  obtain ⟨R, hR⟩ := lagrangianOfHamiltonian_uniform_superlinear hH_bdd hH_conv hH_sup K
  rw [Filter.eventually_comap]
  filter_upwards [Filter.eventually_ge_atTop (max R 1)] with r hr v hv
  subst hv
  have hvR : R ≤ ‖v‖ := (le_max_left R 1).trans hr
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hr)
  refine le_ciInf fun x => ?_
  rw [le_div_iff₀ hv_pos]
  exact hR x v hvR

/-- **Lemma 2.20, subdifferential bound at `0`** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 721–740):
There exists `C > 0` such that every `φ ∈ subdifferential (L x ·) 0` satisfies `‖φ‖ ≤ C`,
uniformly in `x ∈ ℝⁿ`. -/
theorem lagrangianOfHamiltonian_subdifferential_zero_bounded {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    ∃ C > 0, ∀ (x : EuclideanSpace ℝ (Fin n))
      (φ : StrongDual ℝ (EuclideanSpace ℝ (Fin n))),
      φ ∈ AnalysisBase.Convex.subdifferential
        (fun v => (lagrangianOfHamiltonian H x v : EReal)) 0 →
      ‖φ‖ ≤ C := by
  obtain ⟨M, hM⟩ := lagrangianOfHamiltonian_bounded_on_ball hH_bdd hH_conv hH_sup
    (by norm_num : (0 : ℝ) < 2)
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 0 (by simp))
  refine ⟨2 * M + 1, by positivity, fun x φ hφ => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound φ (by positivity) fun v => ?_
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let w : EuclideanSpace ℝ (Fin n) := (‖v‖⁻¹) • v
  have hw_norm : ‖w‖ = 1 := by
    simp [w, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have hw_lt : ‖w‖ < 2 := by linarith
  have hneg_w_lt : ‖-w‖ < 2 := by rw [norm_neg]; exact hw_lt
  have hsub : ∀ u : EuclideanSpace ℝ (Fin n),
      lagrangianOfHamiltonian H x 0 + φ u ≤ lagrangianOfHamiltonian H x u := by
    intro u
    have hu := hφ.2.2 u
    simp only [sub_zero, ← EReal.coe_add, EReal.coe_le_coe_iff] at hu
    exact hu
  have hφw_up : φ w ≤ 2 * M := by
    have h1 := hsub w
    have h2 := (abs_le.mp (hM x w hw_lt)).2
    have h3 := (abs_le.mp (hM x 0 (by simp))).1
    linarith
  have hφw_low : -(2 * M) ≤ φ w := by
    have h1 := hsub (-w)
    rw [map_neg] at h1
    have h2 := (abs_le.mp (hM x (-w) hneg_w_lt)).2
    have h3 := (abs_le.mp (hM x 0 (by simp))).1
    linarith
  have hφw_abs : |φ w| ≤ 2 * M := abs_le.mpr ⟨hφw_low, hφw_up⟩
  have hscale : φ v = ‖v‖ * φ w := by
    have hv_eq : v = ‖v‖ • w := by
      simp [w, smul_smul, mul_inv_cancel₀ hv_pos.ne']
    conv_lhs => rw [hv_eq, map_smul, smul_eq_mul]
  rw [Real.norm_eq_abs, hscale, abs_mul, abs_of_pos hv_pos]
  calc ‖v‖ * |φ w| ≤ ‖v‖ * (2 * M) := mul_le_mul_of_nonneg_left hφw_abs hv_pos.le
    _ ≤ ‖v‖ * (2 * M + 1) := mul_le_mul_of_nonneg_left (by linarith) hv_pos.le
    _ = (2 * M + 1) * ‖v‖ := mul_comm _ _

/-- **Lemma 2.20, Euclidean subgradient bound at `0`** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, `chapter2-HJ.tex`, lines 721–740):
There exists `C > 0` such that every vector subgradient `ξ` of `v ↦ L(x, v)` at `0` satisfies
`‖ξ‖ ≤ C`, uniformly in `x ∈ ℝⁿ`. -/
theorem lagrangianOfHamiltonian_subgradient_zero_bounded {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    ∃ C > 0, ∀ (x ξ : EuclideanSpace ℝ (Fin n)),
      (∀ v, lagrangianOfHamiltonian H x 0 + inner ℝ ξ v ≤ lagrangianOfHamiltonian H x v) →
      ‖ξ‖ ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ :=
    lagrangianOfHamiltonian_subdifferential_zero_bounded hH_bdd hH_conv hH_sup
  refine ⟨C, hC_pos, fun x ξ hξ => ?_⟩
  have hmem : innerSL ℝ ξ ∈ AnalysisBase.Convex.subdifferential
      (fun v => (lagrangianOfHamiltonian H x v : EReal)) 0 := by
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun v => ?_⟩
    simpa only [sub_zero, innerSL_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] using hξ v
  have hle := hC x (innerSL ℝ ξ) hmem
  rwa [innerSL_apply_norm] at hle

end PDEBase.HamiltonJacobi
