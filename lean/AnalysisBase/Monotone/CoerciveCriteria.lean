/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Monotone.Basic

/-!
# Power lower-bound criteria for coercive operators

Sufficient conditions for `AnalysisBase.Monotone.IsCoerciveOperator` from superlinear power lower
bounds at a single base point:

* `AnalysisBase.Monotone.absorb_lower_power`: absorbs any lower nonnegative power into a positive
  multiple of a strictly higher power plus an additive constant.
* `AnalysisBase.Monotone.isCoerciveOperator_of_single_power_lower_bound`: coercivity from an
  eventual radial lower bound `(‖v‖ ^ (p - 1) - C) * (‖v‖ - D) ≤ (A v - A w₀) (v - w₀)` at one
  base point `w₀ ∈ K`.
* `AnalysisBase.Monotone.isCoerciveOperator_of_product_power_lower_bound`: coercivity on a product
  `X × Y` from a lower bound `a * ‖w.1‖ ^ p + b * ‖w.2‖ ^ q - C ≤ (A w - A w₀) (w - w₀)` with
  distinct superlinear exponents `1 < p, q` at one base point `w₀ ∈ K`.
-/

open Filter Set

namespace AnalysisBase.Monotone

/-- A lower nonnegative power on `[0, ∞)` is absorbed by any positive multiple of a strictly higher
power plus a nonnegative constant. -/
theorem absorb_lower_power {p q a C : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (ha : 0 < a) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, 0 ≤ x → C * x ^ p ≤ a * x ^ q + D := by
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (sub_pos.mpr hpq)).eventually_ge_atTop (C / a))
  refine ⟨C * (max R 1) ^ p, by positivity, ?_⟩
  intro x hx
  by_cases hlarge : max R 1 ≤ x
  · have hxpos : 0 < x := zero_lt_one.trans_le ((le_max_right R 1).trans hlarge)
    have hpow := (div_le_iff₀ ha).1 (hR x ((le_max_left R 1).trans hlarge))
    have hm := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx p)
    have heq : x ^ (q - p) * x ^ p = x ^ q := by
      rw [← Real.rpow_add hxpos]
      congr 1
      ring
    have hmain : C * x ^ p ≤ a * x ^ q := by nlinarith [heq]
    exact hmain.trans (le_add_of_nonneg_right (by positivity))
  · have hsmall : x ≤ max R 1 := le_of_not_ge hlarge
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hsmall hp) hC).trans
      (le_add_of_nonneg_left (by positivity))

/-- A radial power lower bound grows superlinearly after division by the radius. -/
private theorem tendsto_rpow_sub_mul_sub_div_atTop {a : ℝ} (ha : 0 < a) (C D : ℝ) :
    Tendsto (fun x : ℝ => (x ^ a - C) * (x - D) / x) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [(tendsto_rpow_atTop ha).eventually_ge_atTop (C + 2 * max M 0),
    eventually_ge_atTop (2 * |D| + 1)] with x hpow hx
  have hxpos : 0 < x := by linarith [abs_nonneg D]
  have hmax : 0 ≤ max M 0 := le_max_right _ _
  have hfirst : 0 ≤ x ^ a - C := by linarith
  have hhalf : x / 2 ≤ x - D := by linarith [le_abs_self D]
  have hprod := mul_le_mul_of_nonneg_left hhalf hfirst
  have hprod' := mul_le_mul_of_nonneg_right hpow (show 0 ≤ x / 2 by positivity)
  apply (le_div_iff₀ hxpos).2
  nlinarith [le_max_left M 0]

/-- An eventual superlinear radial lower bound at a single base point gives coercivity. -/
theorem isCoerciveOperator_of_single_power_lower_bound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} {A : X → StrongDual ℝ X} {w₀ : X} (hw₀ : w₀ ∈ K)
    {p C D R : ℝ} (hp : 1 < p)
    (hbound : ∀ v ∈ K, R ≤ ‖v‖ →
      (‖v‖ ^ (p - 1) - C) * (‖v‖ - D) ≤ (A v - A w₀) (v - w₀)) :
    IsCoerciveOperator K A := by
  refine ⟨w₀, hw₀, ?_⟩
  have hn : Tendsto (fun v : X => ‖v‖) (Bornology.cobounded X ⊓ 𝓟 K) atTop :=
    tendsto_norm_cobounded_atTop.mono_left inf_le_left
  have hlim := (tendsto_rpow_sub_mul_sub_div_atTop (by linarith : 0 < p - 1) C D).comp hn
  apply tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [hn.eventually_ge_atTop R,
    Filter.mem_inf_of_right (Filter.mem_principal_self K)] with v hvR hvK
  exact div_le_div_of_nonneg_right (hbound v hvK hvR) (norm_nonneg v)

/-- Distinct superlinear powers of the two component norms give product coercivity.
Only one base point is needed, as in the definition of coercivity. -/
theorem isCoerciveOperator_of_product_power_lower_bound
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set (X × Y)} {A : X × Y → StrongDual ℝ (X × Y)}
    {w₀ : X × Y} (hw₀ : w₀ ∈ K) {p q a b C : ℝ}
    (hp : 1 < p) (hq : 1 < q) (ha : 0 < a) (hb : 0 < b)
    (hbound : ∀ w ∈ K, a * ‖w.1‖ ^ p + b * ‖w.2‖ ^ q - C ≤
      (A w - A w₀) (w - w₀)) :
    IsCoerciveOperator K A := by
  let r := min p q
  let c := min a b
  have hr : 1 < r := lt_min hp hq
  have hc : 0 < c := lt_min ha hb
  have hn : Tendsto (fun w : X × Y => ‖w‖)
      (Bornology.cobounded (X × Y) ⊓ 𝓟 K) atTop :=
    tendsto_norm_cobounded_atTop.mono_left inf_le_left
  have hlim : Tendsto (fun w : X × Y => c * ‖w‖ ^ (r - 1) - |C|)
      (Bornology.cobounded (X × Y) ⊓ 𝓟 K) atTop := by
    exact tendsto_atTop_add_const_right _ (-|C|)
      (((tendsto_rpow_atTop (by linarith : 0 < r - 1)).comp hn).const_mul_atTop hc)
  refine ⟨w₀, hw₀, tendsto_atTop_mono' _ ?_ hlim⟩
  filter_upwards [hn.eventually_ge_atTop 1,
    Filter.mem_inf_of_right (Filter.mem_principal_self K)] with w hw1 hwK
  have hwp : 0 < ‖w‖ := zero_lt_one.trans_le hw1
  have hpower : c * ‖w‖ ^ r ≤ a * ‖w.1‖ ^ p + b * ‖w.2‖ ^ q := by
    rcases max_choice ‖w.1‖ ‖w.2‖ with hfst | hsnd
    · have heq : ‖w‖ = ‖w.1‖ := hfst
      have hpow := Real.rpow_le_rpow_of_exponent_le hw1 (min_le_left p q)
      have hmul := mul_le_mul hpow (min_le_left a b)
        hc.le (Real.rpow_nonneg (norm_nonneg w) p)
      have hother : 0 ≤ b * ‖w.2‖ ^ q := mul_nonneg hb.le (Real.rpow_nonneg (norm_nonneg _) _)
      rw [heq] at hmul ⊢
      nlinarith
    · have heq : ‖w‖ = ‖w.2‖ := hsnd
      have hpow := Real.rpow_le_rpow_of_exponent_le hw1 (min_le_right p q)
      have hmul := mul_le_mul hpow (min_le_right a b)
        hc.le (Real.rpow_nonneg (norm_nonneg w) q)
      have hother : 0 ≤ a * ‖w.1‖ ^ p := mul_nonneg ha.le (Real.rpow_nonneg (norm_nonneg _) _)
      rw [heq] at hmul ⊢
      nlinarith
  have hC : C ≤ |C| * ‖w‖ := (le_abs_self C).trans
    (le_mul_of_one_le_right (abs_nonneg C) hw1)
  have hpow : ‖w‖ ^ (r - 1) * ‖w‖ = ‖w‖ ^ r := by
    simpa using (Real.rpow_add_one hwp.ne' (r - 1)).symm
  apply (le_div_iff₀ hwp).2
  nlinarith [hbound w hwK]

end AnalysisBase.Monotone
