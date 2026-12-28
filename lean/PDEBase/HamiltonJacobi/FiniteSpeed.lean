/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.FiniteSpeedLemmas

/-!
# Finite Speed of Propagation for Hamilton–Jacobi Equations

This file formalizes Theorem 1.39 (`thm: finite speed of propagation`, `chapter1-HJ.tex`,
lines 1951–1959; proof lines 2059–2062) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications*: if `u` is a viscosity subsolution and `v` is a viscosity supersolution of
`∂_t u + H₀(D_x u, x) = 0` on `(0, R / C) × ℝ^d` (both bounded and uniformly continuous on
`[0, R / C] × ℝ^d`), where `H₀` satisfies the Lipschitz structure conditions with constant `C > 0`,
and `u(0, x) ≤ v(0, x)` for all `x ∈ B(0, R)`, then `u(t, x) ≤ v(t, x)` for all `t ∈ [0, R / C]`
and all `x ∈ B(0, R - C t)`.

## Main declarations

* `PDEBase.HamiltonJacobi.finite_speed_of_propagation`: Tran Theorem 1.39.
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Finite speed of propagation** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
Theorem 1.39, label `thm: finite speed of propagation`, `chapter1-HJ.tex`, lines 1951–1959;
proof lines 2059–2062):

Let `C > 0` and `R > 0`, and suppose `H₀` satisfies the two Lipschitz conditions
`|H₀ p x - H₀ q x| ≤ C ‖p - q‖` and `|H₀ p x - H₀ p y| ≤ C ‖x - y‖ (1 + ‖p‖)`.
Let `u` and `v` be bounded and uniformly continuous on `[0, R / C] × ℝ^d`, respectively a
viscosity subsolution and a viscosity supersolution of `∂_t u + H₀(D_x u, x) = 0` on
`(0, R / C) × ℝ^d`. If `u(0, x) ≤ v(0, x)` for all `x ∈ B(0, R)`, then `u(t, x) ≤ v(t, x)` for
all `t ∈ [0, R / C]` and all `x ∈ B(0, R - C t)`.

Follows Tran's proof directly from `viscositySubsolution_sub_of_sub_sup` (Lemma 1.40) and
`viscositySubsolution_nonpos_in_cone` (Lemma 1.41) applied to `w = u - v`. -/
theorem finite_speed_of_propagation {d : ℕ}
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : Bornology.IsBounded (u '' (Set.Icc 0 (R / C) ×ˢ Set.univ)))
    (hu_uc : UniformContinuousOn u (Set.Icc 0 (R / C) ×ˢ Set.univ))
    (hv_bdd : Bornology.IsBounded (v '' (Set.Icc 0 (R / C) ×ˢ Set.univ)))
    (hv_uc : UniformContinuousOn v (Set.Icc 0 (R / C) ×ˢ Set.univ))
    (hu_sub : IsViscositySubsolution (Set.Ioo 0 (R / C)) (fun _ x p => H₀ p x) u)
    (hv_sup : IsViscositySupersolution (Set.Ioo 0 (R / C)) (fun _ x p => H₀ p x) v)
    (hinit : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, u (0, x) ≤ v (0, x)) :
    ∀ t ∈ Set.Icc 0 (R / C),
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R - C * t), u (t, x) ≤ v (t, x) := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc 0 (R / C) ×ˢ Set.univ
  have hIoo_sub : Set.Ioo 0 (R / C) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ⊆ S :=
    Set.prod_mono Set.Ioo_subset_Icc_self Subset.rfl
  have hw_sub : IsViscositySubsolution (Set.Ioo 0 (R / C)) (fun _ _ p => -C * ‖p‖)
      (fun z => u z - v z) :=
    viscositySubsolution_sub_of_sub_sup isOpen_Ioo hC.le hHp hHx
      (hu_uc.continuousOn.mono hIoo_sub) (hv_uc.continuousOn.mono hIoo_sub) hu_sub hv_sup
  have hw_bdd : Bornology.IsBounded ((fun z => u z - v z) '' S) := by
    obtain ⟨M₁, hM₁⟩ := hu_bdd.subset_closedBall 0
    obtain ⟨M₂, hM₂⟩ := hv_bdd.subset_closedBall 0
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨M₁ + M₂, fun _ ⟨z, hz, hzeq⟩ => ?_⟩
    subst hzeq
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have h1 := hM₁ ⟨z, hz, rfl⟩
    have h2 := hM₂ ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1 h2
    exact le_trans (abs_sub (u z) (v z)) (add_le_add h1 h2)
  have hw_uc : UniformContinuousOn (fun z => u z - v z) S := by
    rw [Metric.uniformContinuousOn_iff] at hu_uc hv_uc ⊢
    intro ε hε
    obtain ⟨δ₁, hδ₁, h₁⟩ := hu_uc (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, h₂⟩ := hv_uc (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a ha b hb hab => ?_⟩
    have hu_d := h₁ a ha b hb (lt_of_lt_of_le hab (min_le_left _ _))
    have hv_d := h₂ a ha b hb (lt_of_lt_of_le hab (min_le_right _ _))
    rw [Real.dist_eq] at hu_d hv_d ⊢
    have htri : |(u a - v a) - (u b - v b)| ≤ |u a - u b| + |v a - v b| := by
      rw [show (u a - v a) - (u b - v b) = (u a - u b) - (v a - v b) by ring]
      exact abs_sub _ _
    linarith
  have hw_init : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, u (0, x) - v (0, x) ≤ 0 :=
    fun x hx => sub_nonpos.mpr (hinit x hx)
  intro t ht x hx
  exact sub_nonpos.mp
    (viscositySubsolution_nonpos_in_cone hC hR hw_bdd hw_uc hw_sub hw_init t ht x hx)

end PDEBase.HamiltonJacobi
