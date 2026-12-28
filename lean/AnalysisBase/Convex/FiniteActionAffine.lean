/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.Perspective
import AnalysisBase.Convex.IntegralFunctional
import AnalysisBase.Convex.FiniteAction

/-!
# Finite action with an affine flux term

The affine terms of Gomes–Ricciardi's `prop_regM` (paper lines 913–967): the functional
`∫ [F(x, m) + m L(x, w / m) + w · ∇u_T] dx dt` plus constants. If its extended integral is finite,
then `m ∈ L^q` and `w ∈ L^β` as in `finite_action_memLp`.

The affine term is a bounded linear functional `g x : E →L[ℝ] ℝ` of the flux, `‖g x‖ ≤ Γ` a.e.
(in the paper `g = ∇u_T` and `Γ = ‖∇u_T‖_∞`). The paper bounds it by Young's inequality with
exponents `r'` and `r`, `Γ |w| ≤ ε |w|^{r'} / m^{r'-1} + c_ε m`, absorbing the first term into the
`L^{r'}` growth of `L` and the second into the `L^q` growth of `F`. Here the same step is done at
the level of the integrand: the perspective of `L + g` is the perspective of `L` plus `g (w)`
(`perspective_add_clm`), and `L + g` has the growth of `L` with a smaller constant, by the
scalar Young inequality `linear_le_eps_power_add` (the term `c_ε m` is the one absorbed into
`F` in `action_pointwise_lower_bound`). The `L¹` bound of `m` (paper line 1120) is not needed
for this step, because the measure is finite. The constants (`∫ u_T m₀` and the boundary term)
do not change finiteness and are not part of the statement.

## Main results

* `AnalysisBase.Convex.linear_le_eps_power_add`: `Γ t ≤ ε t^ρ + K` for `t ≥ 0`.
* `AnalysisBase.Convex.perspective_add_clm`: the perspective of `L + g`.
* `AnalysisBase.Convex.finite_action_memLp_affine`: the integrability conclusion of `prop_regM`
  with the affine term.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace AnalysisBase.Convex

/-- Young's inequality, scalar form: a linear function is dominated by `ε t^ρ` plus a constant,
for any `ε > 0` and `ρ > 1`. -/
theorem linear_le_eps_power_add {Γ ε ρ : ℝ} (hΓ : 0 ≤ Γ) (hε : 0 < ε) (hρ : 1 < ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → Γ * t ≤ ε * t ^ ρ + K := by
  set M : ℝ := (Γ / ε) ^ (1 / (ρ - 1)) with hM
  have hM0 : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  have hMρ : M ^ (ρ - 1) = Γ / ε := by
    rw [hM, ← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ (by linarith),
      Real.rpow_one]
  refine ⟨Γ * M, by positivity, fun t ht => ?_⟩
  have hεt : 0 ≤ ε * t ^ ρ := by have := Real.rpow_nonneg ht ρ; positivity
  by_cases htM : t ≤ M
  · nlinarith [mul_le_mul_of_nonneg_left htM hΓ]
  · push Not at htM
    have htpos : 0 < t := lt_of_le_of_lt hM0 htM
    have h1 : M ^ (ρ - 1) ≤ t ^ (ρ - 1) := Real.rpow_le_rpow hM0 htM.le (by linarith)
    have h2 : t ^ ρ = t ^ (ρ - 1) * t := by
      have := Real.rpow_add_one htpos.ne' (ρ - 1)
      rwa [sub_add_cancel] at this
    have h3 : Γ * t ≤ ε * t ^ ρ := by
      rw [h2]
      calc Γ * t = ε * ((Γ / ε) * t) := by field_simp
        _ ≤ ε * (t ^ (ρ - 1) * t) := by
          gcongr
          rw [← hMρ]; exact h1
    have : 0 ≤ Γ * M := by positivity
    linarith

section Perspective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The perspective of `L + g`, for a continuous linear functional `g`, is the perspective of `L`
plus `g (w)`: `m (L + g)(w / m) = m L (w / m) + g (w)` for `m > 0`, and the value at the vacuum
and the infinite values are unchanged. -/
theorem perspective_add_clm (L : E → ℝ) (g : E →L[ℝ] ℝ) (m : ℝ) (w : E) :
    perspective (fun v => L v + g v) (m, w) = perspective L (m, w) + ((g w : ℝ) : EReal) := by
  by_cases hm : 0 < m
  · rw [perspective_of_pos _ hm, perspective_of_pos _ hm, ← EReal.coe_add]
    congr 1
    rw [map_smul, smul_eq_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  · by_cases hz : ((m, w) : ℝ × E) = 0
    · have hw : w = 0 := by simpa using congrArg Prod.snd hz
      rw [hz, perspective_zero, perspective_zero, hw]
      simp
    · rw [perspective_of_not_pos _ hm hz, perspective_of_not_pos _ hm hz]
      exact (EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)).symm

end Perspective

section Main

variable {α : Type*} [MeasurableSpace α] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Finite action with the affine flux term gives the paper's integrability** (`prop_regM`,
paper lines 913–967). If `F(x, s) ≥ C⁻¹ s^q - C` for `s ≥ 0`, `L(x, v) ≥ C⁻¹ ‖v‖^ρ - C`, the
functionals `g x` are bounded by `Γ`, and the extended integral of
`F(x, m) + P_{L(x)}(m, w) + g x (w)` is finite, then a.e. `m ≥ 0` and `w = 0` where `m = 0`,
`m ∈ L^q`, `w ∈ L^β` with `β = q ρ / (ρ + q - 1)`, and `‖w‖^ρ / m^(ρ-1)` is integrable on
`{m > 0}`. No measurability of `F`, `L`, `g` and no integrability of `m`, `w` is assumed. -/
theorem finite_action_memLp_affine (μ : Measure α) [IsFiniteMeasure μ]
    (F : α → ℝ → ℝ) (L : α → E → ℝ) (g : α → E →L[ℝ] ℝ) (Γ q ρ C : ℝ) (hΓ : 0 ≤ Γ)
    (hq : 1 < q) (hρ : 1 < ρ) (hC : 0 < C)
    (hF : ∀ᵐ x ∂μ, ∀ s, 0 ≤ s → C⁻¹ * s ^ q - C ≤ F x s)
    (hL : ∀ᵐ x ∂μ, ∀ v, C⁻¹ * ‖v‖ ^ ρ - C ≤ L x v)
    (hg : ∀ᵐ x ∂μ, ‖g x‖ ≤ Γ)
    (m : α → ℝ) (w : α → E) (hm : AEStronglyMeasurable m μ) (hw : AEStronglyMeasurable w μ)
    (hfinite : erealIntegral μ (fun x =>
      (F x (m x) : EReal) + perspective (L x) (m x, w x) + ((g x (w x) : ℝ) : EReal)) < ⊤) :
    (∀ᵐ x ∂μ, 0 ≤ m x ∧ (m x = 0 → w x = 0)) ∧
    MemLp m (ENNReal.ofReal q) μ ∧
    MemLp w (ENNReal.ofReal (q * ρ / (ρ + q - 1))) μ ∧
    Integrable (fun x => if 0 < m x then ‖w x‖ ^ ρ / (m x) ^ (ρ - 1) else 0) μ := by
  obtain ⟨K, hK0, hK⟩ := linear_le_eps_power_add (ρ := ρ) hΓ
    (show 0 < 1 / (2 * C) by positivity) hρ
  set C' : ℝ := max (2 * C) (C + K) with hC'
  have hC'pos : 0 < C' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hCC' : C ≤ C' := by
    refine le_trans ?_ (le_max_left _ _)
    linarith
  have hinv : C'⁻¹ ≤ 1 / (2 * C) := by
    rw [one_div]
    exact inv_anti₀ (by positivity) (le_max_left _ _)
  refine finite_action_memLp μ F (fun x v => L x v + g x v) q ρ C' hq hρ hC'pos ?_ ?_ m w hm hw
    ?_
  · filter_upwards [hF] with x hx s hs
    have h1 : 0 ≤ s ^ q := Real.rpow_nonneg hs q
    have h2 : C'⁻¹ * s ^ q ≤ C⁻¹ * s ^ q :=
      mul_le_mul_of_nonneg_right (inv_anti₀ hC hCC') h1
    linarith [hx s hs]
  · filter_upwards [hL, hg] with x hx hgx v
    have h1 : |g x v| ≤ Γ * ‖v‖ := by
      rw [← Real.norm_eq_abs]
      exact ((g x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hgx (norm_nonneg v))
    have h2 := hK ‖v‖ (norm_nonneg v)
    have h3 : C'⁻¹ * ‖v‖ ^ ρ ≤ 1 / (2 * C) * ‖v‖ ^ ρ :=
      mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg (norm_nonneg v) ρ)
    have h4 : C⁻¹ * ‖v‖ ^ ρ = 2 * (1 / (2 * C) * ‖v‖ ^ ρ) := by field_simp
    have h5 := hx v
    have h6 := neg_abs_le (g x v)
    have h7 : C + K ≤ C' := le_max_right _ _
    linarith
  · have heq : (fun x => (F x (m x) : EReal) +
          perspective (fun v => L x v + g x v) (m x, w x)) =
        fun x => (F x (m x) : EReal) + perspective (L x) (m x, w x) +
          ((g x (w x) : ℝ) : EReal) := by
      funext x
      rw [perspective_add_clm, add_assoc]
    rw [heq]
    exact hfinite

end Main

end AnalysisBase.Convex
