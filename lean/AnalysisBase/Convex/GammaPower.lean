/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The gamma-power map

Continuity, growth, monotonicity, and a shifted coercive bound for
`x ↦ ‖x‖ ^ (γ - 2) • x`, for every `γ > 1` in a real inner product space.

Source: Gomes–Üçer, `gomesExistenceStructureFirstOrder2026`, `main.tex`
lines 1516–1519, 1542–1544, and 1548; GU-EARLY-PLAN, P1–P4.
The combined expression takes the value zero at the origin, including when `1 < γ < 2`.
-/

open scoped Topology

namespace AnalysisBase.Convex

/-- The power-duality map has exactly power growth. -/
theorem norm_norm_rpow_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ} (hγ : 1 < γ) (x : E) :
    ‖‖x‖ ^ (γ - 2) • x‖ = ‖x‖ ^ (γ - 1) := by
  rw [norm_smul, Real.norm_rpow_of_nonneg (norm_nonneg x), norm_norm,
    ← Real.rpow_add_one' (norm_nonneg x) (by linarith)]
  congr 1
  ring

/-- The power-duality map is continuous, including its value zero at the origin. -/
theorem continuous_norm_rpow_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ} (hγ : 1 < γ) :
    Continuous (fun x : E => ‖x‖ ^ (γ - 2) • x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    simp only [ContinuousAt, smul_zero]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_norm_rpow_smul hγ]
    have hc : ContinuousAt (fun x : E => ‖x‖ ^ (γ - 1)) 0 :=
      continuousAt_id.norm.rpow_const (Or.inr (by linarith))
    simpa only [norm_zero, Real.zero_rpow (by linarith : γ - 1 ≠ 0)] using hc.tendsto
  · exact (continuousAt_id.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx))).smul
      continuousAt_id

private lemma inner_norm_rpow_smul_self
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ} (hγ : 1 < γ) (x : E) :
    inner ℝ (‖x‖ ^ (γ - 2) • x) x = ‖x‖ ^ γ := by
  rw [real_inner_smul_left, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
    ← Real.rpow_add_one' (norm_nonneg x) (by linarith),
    ← Real.rpow_add_one' (norm_nonneg x) (by linarith)]
  congr 1
  ring

/-- Monotonicity of the power-duality map. -/
theorem inner_norm_rpow_smul_sub_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ} (hγ : 1 < γ) (x y : E) :
    0 ≤ inner ℝ (‖x‖ ^ (γ - 2) • x - ‖y‖ ^ (γ - 2) • y) (x - y) := by
  have hxy := real_inner_le_norm (‖x‖ ^ (γ - 2) • x) y
  have hyx := real_inner_le_norm (‖y‖ ^ (γ - 2) • y) x
  rw [norm_norm_rpow_smul hγ] at hxy hyx
  have hm : 0 ≤ (‖x‖ ^ (γ - 1) - ‖y‖ ^ (γ - 1)) * (‖x‖ - ‖y‖) := by
    rcases le_total ‖y‖ ‖x‖ with h | h
    · exact mul_nonneg
        (sub_nonneg.mpr (Real.rpow_le_rpow (norm_nonneg y) h (by linarith)))
        (sub_nonneg.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.rpow_le_rpow (norm_nonneg x) h (by linarith)))
        (sub_nonpos.mpr h)
  have hp (z : E) : ‖z‖ ^ (γ - 1) * ‖z‖ = ‖z‖ ^ γ := by
    rw [← Real.rpow_add_one' (norm_nonneg z) (by linarith)]
    congr 1
    ring
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    inner_norm_rpow_smul_self hγ, inner_norm_rpow_smul_self hγ]
  nlinarith [hp x, hp y]

-- Adapted from the scaled Young argument in
-- Papers/FerreiraGomesUcer2025/PilotReprove.lean; no cross-paper import.
private lemma young_epsilon {p q ε : ℝ} (hc : p.HolderConjugate q) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a * b ≤ K * a ^ p + ε * b ^ q := by
  have hp0 : 0 < p := hc.pos
  have hq : 0 < q := hc.symm.pos
  let t := (ε * q) ^ q⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos (mul_pos hε hq) _
  have htq : t ^ q = ε * q := Real.rpow_inv_rpow (mul_pos hε hq).le hq.ne'
  refine ⟨1 / (t ^ p * p), by positivity, ?_⟩
  intro a b ha hb
  have hy := Real.young_inequality_of_nonneg (div_nonneg ha ht.le)
    (mul_nonneg ht.le hb) hc
  have hp : (a / t) * (t * b) = a * b := by field_simp
  rw [hp, Real.div_rpow ha ht.le, Real.mul_rpow ht.le hb, htq] at hy
  convert hy using 1
  field_simp

/-- The shifted power-duality pairing controls the power norm up to base-point energy. -/
theorem inner_norm_rpow_smul_sub_lower_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ} (hγ : 1 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : E,
      (1 / 2 : ℝ) * ‖x‖ ^ γ - C * ‖y‖ ^ γ ≤
        inner ℝ (‖x‖ ^ (γ - 2) • x - ‖y‖ ^ (γ - 2) • y) (x - y) := by
  have hc := Real.HolderConjugate.conjExponent hγ
  obtain ⟨K₁, hK₁, h₁⟩ := young_epsilon hc (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨K₂, hK₂, h₂⟩ := young_epsilon hc.symm (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨K₁ + K₂, add_nonneg hK₁ hK₂, ?_⟩
  intro x y
  have hp (z : E) : (‖z‖ ^ (γ - 1)) ^ Real.conjExponent γ = ‖z‖ ^ γ := by
    rw [← Real.rpow_mul (norm_nonneg z), hc.sub_one_mul_conj]
  have hxy := h₁ ‖y‖ (‖x‖ ^ (γ - 1)) (norm_nonneg _) (by positivity)
  rw [hp] at hxy
  have hyx := h₂ (‖y‖ ^ (γ - 1)) ‖x‖ (by positivity) (norm_nonneg _)
  rw [hp] at hyx
  have hxy' := real_inner_le_norm (‖x‖ ^ (γ - 2) • x) y
  have hyx' := real_inner_le_norm (‖y‖ ^ (γ - 2) • y) x
  rw [norm_norm_rpow_smul hγ] at hxy' hyx'
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    inner_norm_rpow_smul_self hγ, inner_norm_rpow_smul_self hγ]
  have hy : 0 ≤ ‖y‖ ^ γ := by positivity
  nlinarith

end AnalysisBase.Convex
