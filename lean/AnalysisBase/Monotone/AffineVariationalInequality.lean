/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Monotone.VariationalInequality

/-!
# Affine variational inequalities and superlinear coercivity

Source: Gomes–Üçer, `main.tex`, definition `def:prelim` (lines 1130–1140), theorem
`thm:monotone.abstract-weak` (1168–1184), and the regularized existence argument
(1456, 1534–1550); deliverables V1–V2 of `GU_EARLY_PLAN.md`, section 9.

The affine result applies `exists_strong_vi` in coordinates centred at an admissible origin.
The coercivity criterion adapts the asymptotic argument of
`Papers.FerreiraGomesUcer2025.PilotReprove.coercive_of_power_lower_bound` to an eventual bound,
without importing the paper module.
-/

open Filter Set

namespace AnalysisBase.Monotone

/-- Strong VI on an affine translate, using coordinates based at an admissible origin. Injectivity
of the embedding `i` is not needed: see `exists_strong_vi_affine` for the version that assumes it.
-/
theorem exists_strong_vi_affine_of_linear
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (i : X →ₗ[ℝ] Y) (z₀ : Y)
    {K : Set X} (hK : Convex ℝ K) (hK_closed : IsClosed K) (hzero : (0 : X) ∈ K)
    (A : Y → StrongDual ℝ X)
    (hmono : AnalysisBase.Monotone.IsMonotoneOperator K (fun x => A (z₀ + i x)))
    (hcoer : Tendsto (fun x : X => (A (z₀ + i x) - A z₀) x / ‖x‖)
      (Bornology.cobounded X ⊓ 𝓟 K) atTop)
    (hhemi : AnalysisBase.Monotone.IsHemicontinuousOperator K (fun x => A (z₀ + i x))) :
    ∃ x ∈ K, ∀ y ∈ K, 0 ≤ A (z₀ + i x) (y - x) := by
  apply exists_strong_vi hX hK hK_closed hmono ?_ hhemi
  refine ⟨0, hzero, ?_⟩
  simpa only [map_zero, add_zero, sub_zero] using hcoer

/-- Strong VI on an affine translate, using coordinates based at an admissible origin. -/
theorem exists_strong_vi_affine
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (i : X →ₗ[ℝ] Y) (hi : Function.Injective i) (z₀ : Y)
    {K : Set X} (hK : Convex ℝ K) (hK_closed : IsClosed K) (hzero : (0 : X) ∈ K)
    (A : Y → StrongDual ℝ X)
    (hmono : AnalysisBase.Monotone.IsMonotoneOperator K (fun x => A (z₀ + i x)))
    (hcoer : Tendsto (fun x : X => (A (z₀ + i x) - A z₀) x / ‖x‖)
      (Bornology.cobounded X ⊓ 𝓟 K) atTop)
    (hhemi : AnalysisBase.Monotone.IsHemicontinuousOperator K (fun x => A (z₀ + i x))) :
    ∃ x ∈ K, ∀ y ∈ K, 0 ≤ A (z₀ + i x) (y - x) :=
  exists_strong_vi_affine_of_linear hX i z₀ hK hK_closed hzero A hmono hcoer hhemi

/-- A uniform superlinear lower bound at an admissible origin gives project coercivity. -/
theorem isCoerciveOperator_of_rpow_lower_bound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hzero : (0 : X) ∈ K) {A : X → StrongDual ℝ X}
    {r c C R : ℝ} (hr : 1 < r) (hc : 0 < c)
    (hbound : ∀ x ∈ K, R ≤ ‖x‖ → c * ‖x‖ ^ r - C ≤ (A x - A 0) x) :
    AnalysisBase.Monotone.IsCoerciveOperator K A := by
  refine ⟨0, hzero, tendsto_atTop.2 ?_⟩
  intro M
  apply eventually_inf_principal.2
  have hn : Tendsto (fun x : X => ‖x‖) (Bornology.cobounded X) atTop :=
    tendsto_norm_cobounded_atTop
  have hp := (tendsto_rpow_atTop (by linarith : 0 < r - 1)).comp hn
  filter_upwards [hp.eventually_ge_atTop ((M + |C|) / c),
    hn.eventually_ge_atTop 1, hn.eventually_ge_atTop R] with x hpx hnx hRx
  intro hx
  have hpos : 0 < ‖x‖ := by linarith
  have hpow : ‖x‖ ^ (r - 1) * ‖x‖ = ‖x‖ ^ r := by
    nth_rw 2 [← Real.rpow_one ‖x‖]
    rw [← Real.rpow_add hpos]
    congr 1
    ring
  have hlarge : M + |C| ≤ c * ‖x‖ ^ (r - 1) := by
    have hh := (div_le_iff₀ hc).mp hpx
    simpa [mul_comm] using hh
  have hh := mul_le_mul_of_nonneg_right hlarge hpos.le
  rw [mul_assoc, hpow] at hh
  have hCx : |C| ≤ |C| * ‖x‖ := le_mul_of_one_le_right (abs_nonneg C) hnx
  simp only [sub_zero]
  apply (le_div_iff₀ hpos).2
  have hB := hbound x hx hRx
  have hC := le_abs_self C
  nlinarith

end AnalysisBase.Monotone
