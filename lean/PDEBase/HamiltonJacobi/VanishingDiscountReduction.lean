/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.VanishingDiscountBase
import PDEBase.HamiltonJacobi.VanishingDiscountDuality
import PDEBase.HamiltonJacobi.VanishingDiscountLimits
import AnalysisBase.Convex.Duality

/-!
# The reduction to a Hamiltonian with linear growth

Tran's proof of Theorem 6.9 begins "by the reduction step earlier" (`chapter-convextorus.tex`,
lines 52–86 and 476–478): since `‖Dv^λ‖ ≤ C` uniformly, `H` may be replaced by a Hamiltonian
`H̃ = H_L̃` that agrees with `H` for `‖p‖ ≤ C` and has the form `max_{|v| ≤ h} (p · v - L̃(y, v))`.
The book truncates `H` by hand. Here `L̃(y, v) = sup_{‖p‖ ≤ ρ + 1} (p · v - H(y, p))` is the
truncated Legendre transform, and `H_L̃ = H` on `‖p‖ ≤ ρ` for `h` larger than the subgradients of
the convex function `H(y, ·)` on that ball. This file builds `L̃`.

## Main declarations

* `PDEBase.HamiltonJacobi.exists_cost_eq_on_ball`
-/

set_option autoImplicit false

open Set Filter Topology Metric
open AnalysisBase.Domains

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **The truncated Legendre transform**: for `H` periodic, coercive and convex in `p`, and any
`ρ`, there are `h > 0` and a periodic cost `L̃` with `H_L̃(y, p) = H(y, p)` for `‖p‖ ≤ ρ`. -/
theorem exists_cost_eq_on_ball {n : ℕ} {H : E n → E n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y)) (ρ : ℝ) :
    ∃ h : ℝ, 0 < h ∧ ∃ L : PeriodicContinuousBall n h,
      ∀ y p, ‖p‖ ≤ ρ → evalHamiltonian h L.1 y p = H y p := by
  obtain ⟨B, hB⟩ := bounded_of_periodic_fst hH (|ρ| + 2)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0 (by simp; positivity))
  set h : ℝ := 2 * B + 1 with hhdef
  have hh : 0 < h := by positivity
  set K : Set (E n) := Metric.closedBall 0 (|ρ| + 1) with hK
  let Lc : E n × E n → ℝ := fun q => sSup ((fun p => inner ℝ p q.2 - H q.1 p) '' K)
  have hcont : Continuous Lc :=
    (isCompact_closedBall (0 : E n) (|ρ| + 1)).continuous_sSup
      (f := fun (q : E n × E n) (p : E n) => inner ℝ p q.2 - H q.1 p)
      ((continuous_snd.inner (continuous_snd.comp continuous_fst)).sub
        (hH.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  have hper : ∀ v ∈ Metric.closedBall (0 : E n) h, IsPeriodic (fun y => Lc (y, v)) := by
    intro v _ k y
    simp only [Lc, hH.periodic k y]
  have hLc : IsPeriodicContinuousOnBall h Lc := ⟨hcont.continuousOn, hper⟩
  refine ⟨h, hh, ⟨Lc, hLc⟩, fun y p₀ hp₀ => ?_⟩
  have hbdd : ∀ w : E n, BddAbove ((fun p => inner ℝ p w - H y p) '' K) := fun w =>
    ((isCompact_closedBall (0 : E n) (|ρ| + 1)).image_of_continuousOn
      ((continuous_id.inner continuous_const).sub (hH.continuous.comp
        (continuous_const.prodMk continuous_id))).continuousOn).bddAbove
  have hp₀K : p₀ ∈ K := by
    rw [hK, mem_closedBall_zero_iff]
    linarith [le_abs_self ρ]
  apply le_antisymm
  · refine evalHamiltonian_le_of_forall hh fun w _ => ?_
    have : inner ℝ p₀ w - H y p₀ ≤ Lc (y, w) := le_csSup (hbdd w) ⟨p₀, hp₀K, rfl⟩
    show inner ℝ p₀ w - Lc (y, w) ≤ H y p₀
    linarith
  · obtain ⟨φ, hφ⟩ := AnalysisBase.Convex.exists_subgradient_of_continuousAt isOpen_univ
      (hconv y) (mem_univ p₀)
          (hH.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
    set w₀ : E n := (InnerProductSpace.toDual ℝ (E n)).symm φ with hw₀
    have hφw : ∀ x, φ x = inner ℝ w₀ x := fun x => by
      rw [hw₀, InnerProductSpace.toDual_symm_apply]
    have hnorm : ‖w₀‖ ≤ 2 * B := by
      by_cases hw : w₀ = 0
      · rw [hw, norm_zero]; positivity
      · have hwpos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw
        set e : E n := ‖w₀‖⁻¹ • w₀ with he
        have hen : ‖e‖ = 1 := by
          rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwpos.ne']
        have hinner : inner ℝ w₀ e = ‖w₀‖ := by
          rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp
        have h1 := hφ (p₀ + e) (mem_univ _)
        rw [add_sub_cancel_left, hφw, hinner] at h1
        have h2 := hB y (p₀ + e) (by
          have := norm_add_le p₀ e
          rw [hen] at this
          linarith [le_abs_self ρ])
        have h3 := hB y p₀ (by linarith [le_abs_self ρ, abs_nonneg ρ])
        linarith [(abs_le.mp h2).2, (abs_le.mp h3).1]
    have hw₀ball : w₀ ∈ Metric.closedBall (0 : E n) h := by
      rw [mem_closedBall_zero_iff]; linarith
    have hL₀ : Lc (y, w₀) ≤ inner ℝ p₀ w₀ - H y p₀ := by
      refine csSup_le ⟨_, 0, mem_closedBall_self (by positivity), rfl⟩ ?_
      rintro _ ⟨p, _, rfl⟩
      have := hφ p (mem_univ _)
      rw [hφw, inner_sub_right, ← real_inner_comm w₀ p, ← real_inner_comm w₀ p₀] at this
      show inner ℝ p w₀ - H y p ≤ inner ℝ p₀ w₀ - H y p₀
      linarith
    have := le_evalHamiltonian_of_mem (φ := Lc) hLc y p₀ hw₀ball
    linarith

/-- `H_L` is periodic and coercive for every periodic cost `L` on the ball of radius `h > 0`. -/
theorem isPeriodicCoerciveHamiltonian_evalHamiltonian {n : ℕ} {h : ℝ} (hh : 0 < h)
    (L : PeriodicContinuousBall n h) : IsPeriodicCoerciveHamiltonian (evalHamiltonian h L.1) where
  continuous := (evalHamiltonian_properties hh L.2).1
  periodic k y p := (evalHamiltonian_properties hh L.2).2.1 p k y
  coercive M := by
    obtain ⟨m, hm⟩ := exists_abs_le_of_isPeriodicContinuousOnBall L.2
    refine ⟨max ((M + m) / h) 1, fun y p hp => ?_⟩
    have hp1 : 1 ≤ ‖p‖ := (le_max_right _ _).trans hp
    have hp0 : 0 < ‖p‖ := by linarith
    have hw : (h / ‖p‖) • p ∈ Metric.closedBall (0 : E n) h := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hh hp0)]
      field_simp
      exact le_refl _
    have h1 := le_evalHamiltonian_of_mem L.2 y p hw
    have h2 := (abs_le.mp (hm y _ hw)).2
    have h3 : inner ℝ p ((h / ‖p‖) • p) = h * ‖p‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    have h4 : (M + m) / h ≤ ‖p‖ := (le_max_left _ _).trans hp
    rw [div_le_iff₀ hh] at h4
    rw [h3] at h1
    nlinarith

/-- A bounded Lipschitz viscosity solution of the `H`-equation is one of the `H̃`-equation when
`H̃ = H` on the ball containing its gradients. -/
lemma isStaticViscositySolution_of_eq_on_ball {n : ℕ} {H H' : E n → E n → ℝ} {ρ : ℝ}
    (heq : ∀ y p, ‖p‖ ≤ ρ → H' y p = H y p) {a : ℝ} {p₀ : E n} {v : E n → ℝ} {K : NNReal}
    (hK : LipschitzWith K v) (hKρ : (K : ℝ) ≤ ρ)
    (hv : IsStaticViscositySolution Set.univ (fun y r q => a * r + H y (p₀ + q)) v)
    (hp₀ : ‖p₀‖ ≤ ρ - K) :
    IsStaticViscositySolution Set.univ (fun y r q => a * r + H' y (p₀ + q)) v := by
  rw [isStaticViscositySolution_iff_of_isOpen isOpen_univ] at hv ⊢
  obtain ⟨hsub, hsup⟩ := hv
  refine ⟨fun y _ q hq => ?_, fun y _ q hq => ?_⟩
  · have hqK := AnalysisBase.Convex.norm_le_of_isSupergradient_lipschitz hK hq
    have h1 := hsub y trivial q hq
    have : ‖p₀ + q‖ ≤ ρ := (norm_add_le _ _).trans (by linarith)
    rw [heq y _ this]
    exact h1
  · have hqK := AnalysisBase.Convex.norm_le_of_isSubgradient_lipschitz hK hq
    have h1 := hsup y trivial q hq
    have : ‖p₀ + q‖ ≤ ρ := (norm_add_le _ _).trans (by linarith)
    rw [heq y _ this]
    exact h1

end PDEBase.HamiltonJacobi

end
