/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.Perspective
import AnalysisBase.Convex.IntegralFunctional

/-!
# Finite action and integrability

Finite density–flux action implies integrability of the density and flux with the exponents of
Gomes–Ricciardi (paper `prop_regM`, lines 913–967, and line 1120). The action is
`∫ (F(x, m) + m L(x, w / m))`, with the perspective convention of `Convex.Perspective`.
If `F(x, ·) ≥ C⁻¹ s^q - C` on `s ≥ 0` and `L(x, ·) ≥ C⁻¹ ‖v‖^ρ - C`, finite action on a finite
measure space gives `m ≥ 0`, `w = 0` where `m = 0`, `m ∈ L^q`, `‖w‖^ρ / m^(ρ-1) ∈ L¹` and
`w ∈ L^β` with `β = q ρ / (ρ + q - 1)` (for `ρ = r'` this is the paper's `q r / (q r - q + 1)`).

The paper's proof also handles the affine terms `∫ w · ∇u_T` of the functional; they are not part
of this statement (see `docs/proposals/GR-CONVEX-1.md`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace AnalysisBase.Convex

/-- A linear function is dominated by a superlinear power plus a constant. -/
theorem linear_le_power_add {C q : ℝ} (hC : 0 < C) (hq : 1 < q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℝ, 0 ≤ m → C * m ≤ (1 / (2 * C)) * m ^ q + K := by
  set M : ℝ := (2 * C ^ 2) ^ (1 / (q - 1)) with hM
  have hM0 : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  have hMq : M ^ (q - 1) = 2 * C ^ 2 := by
    rw [hM, ← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ (by linarith),
      Real.rpow_one]
  refine ⟨C * M, by positivity, fun m hm => ?_⟩
  by_cases hmM : m ≤ M
  · have : 0 ≤ (1 / (2 * C)) * m ^ q := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hmM hC.le]
  · push Not at hmM
    have hmpos : 0 < m := lt_of_le_of_lt hM0 hmM
    have h1 : M ^ (q - 1) ≤ m ^ (q - 1) := Real.rpow_le_rpow hM0 hmM.le (by linarith)
    have h2 : m ^ q = m ^ (q - 1) * m := by
      have := Real.rpow_add_one hmpos.ne' (q - 1)
      rwa [sub_add_cancel] at this
    have h3 : C * m ≤ (1 / (2 * C)) * m ^ q := by
      rw [h2]
      calc C * m = (1 / (2 * C)) * ((2 * C ^ 2) * m) := by field_simp
        _ ≤ (1 / (2 * C)) * (m ^ (q - 1) * m) := by
          gcongr
          rw [← hMq]; exact h1
    have : 0 ≤ C * M := by positivity
    linarith

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise lower bound for the action at finite values. With `K` depending only on `C` and
`q`: if `F₀(s) ≥ C⁻¹ s^q - C` and `L₀(v) ≥ C⁻¹ ‖v‖^ρ - C`, then at every point of the finite domain
of the perspective the action `F₀(m) + P_{L₀}(m, w)` is at least
`(2C)⁻¹ m^q + C⁻¹ ‖w‖^ρ / m^(ρ-1) - K`. -/
theorem action_pointwise_lower_bound {C q ρ : ℝ} (hC : 0 < C) (hq : 1 < q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (F₀ : ℝ → ℝ) (L₀ : E → ℝ),
      (∀ s, 0 ≤ s → C⁻¹ * s ^ q - C ≤ F₀ s) → (∀ v, C⁻¹ * ‖v‖ ^ ρ - C ≤ L₀ v) →
      ∀ (m : ℝ) (w : E), 0 ≤ m → (m = 0 → w = 0) →
        (((1 / (2 * C)) * m ^ q + C⁻¹ * (if 0 < m then ‖w‖ ^ ρ / m ^ (ρ - 1) else 0) - K : ℝ) :
          EReal) ≤ (F₀ m : EReal) + perspective L₀ (m, w) := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := linear_le_power_add hC hq
  refine ⟨C + K₁, by positivity, fun F₀ L₀ hF hL m w hm hw => ?_⟩
  rcases hm.eq_or_lt with rfl | hm
  · have hw0 := hw rfl
    subst hw0
    have : ((0 : ℝ), (0 : E)) = (0 : ℝ × E) := rfl
    rw [this, perspective_zero, add_zero, EReal.coe_le_coe_iff]
    have h0 := hF 0 le_rfl
    have hq0 : (0 : ℝ) ^ q = 0 := Real.zero_rpow (by linarith)
    simp only [hq0, mul_zero, lt_self_iff_false, ↓reduceIte, add_zero, zero_sub] at h0 ⊢
    linarith
  · rw [perspective_of_pos L₀ hm, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [hm, ↓reduceIte]
    have hb := perspective_lower_bound L₀ ρ C hL hm w
    rw [perspective_toReal_of_pos L₀ hm] at hb
    have hF' := hF m hm.le
    have hK := hK₁ m hm.le
    have hid : ‖w‖ ^ ρ / m ^ (ρ - 1) = ‖w‖ ^ ρ * m ^ (1 - ρ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hm.le]; congr 2; ring
    have e1 : C⁻¹ * m ^ q = 2 * ((1 / (2 * C)) * m ^ q) := by field_simp
    have e2 : C⁻¹ * (‖w‖ ^ ρ * m ^ (1 - ρ)) = C⁻¹ * ‖w‖ ^ ρ * m ^ (1 - ρ) := by ring
    rw [hid, e2]
    linarith

end Pointwise

/-- Young's inequality in the form used for the flux exponent `β = q ρ / (ρ + q - 1)`:
`x^β ≤ (q x^ρ M^(1-ρ) + (ρ-1) M^q) / (ρ + q - 1)`. -/
theorem flux_young {q ρ : ℝ} (hq : 1 < q) (hρ : 1 < ρ) {x M : ℝ} (hx : 0 ≤ x) (hM : 0 < M) :
    x ^ (q * ρ / (ρ + q - 1)) ≤
      (q / (ρ + q - 1)) * (x ^ ρ * M ^ (1 - ρ)) + ((ρ - 1) / (ρ + q - 1)) * M ^ q := by
  have hD : 0 < ρ + q - 1 := by linarith
  have h1 : 0 ≤ x ^ ρ * M ^ (1 - ρ) :=
    mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hM.le _)
  have h2 : 0 ≤ M ^ q := Real.rpow_nonneg hM.le _
  have key : x ^ (q * ρ / (ρ + q - 1)) =
      (x ^ ρ * M ^ (1 - ρ)) ^ (q / (ρ + q - 1)) * (M ^ q) ^ ((ρ - 1) / (ρ + q - 1)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hx _) (Real.rpow_nonneg hM.le _), ← Real.rpow_mul hx,
      ← Real.rpow_mul hM.le, ← Real.rpow_mul hM.le, mul_assoc, ← Real.rpow_add hM]
    have : (1 - ρ) * (q / (ρ + q - 1)) + q * ((ρ - 1) / (ρ + q - 1)) = 0 := by
      field_simp; ring
    rw [this, Real.rpow_zero, mul_one]
    congr 1
    ring
  rw [key]
  exact Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity) h1 h2
    (by field_simp; ring)

section Main

variable {α : Type*} [MeasurableSpace α] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Finite action for measurable density and flux (see `finite_action_memLp`). -/
theorem finite_action_memLp_of_measurable (μ : Measure α) [IsFiniteMeasure μ]
    (F : α → ℝ → ℝ) (L : α → E → ℝ) (q ρ C : ℝ) (hq : 1 < q) (hρ : 1 < ρ) (hC : 0 < C)
    (hF : ∀ᵐ x ∂μ, ∀ s, 0 ≤ s → C⁻¹ * s ^ q - C ≤ F x s)
    (hL : ∀ᵐ x ∂μ, ∀ v, C⁻¹ * ‖v‖ ^ ρ - C ≤ L x v)
    (m : α → ℝ) (w : α → E) (hm : Measurable m) (hw : Measurable w)
    (hfinite : erealIntegral μ (fun x =>
      (F x (m x) : EReal) + perspective (L x) (m x, w x)) < ⊤) :
    (∀ᵐ x ∂μ, 0 ≤ m x ∧ (m x = 0 → w x = 0)) ∧
    MemLp m (ENNReal.ofReal q) μ ∧
    MemLp w (ENNReal.ofReal (q * ρ / (ρ + q - 1))) μ ∧
    Integrable (fun x => if 0 < m x then ‖w x‖ ^ ρ / (m x) ^ (ρ - 1) else 0) μ := by
  obtain ⟨K, hK0, hK⟩ := action_pointwise_lower_bound (E := E) (C := C) (q := q) (ρ := ρ) hC hq
  set G : α → EReal := fun x => (F x (m x) : EReal) + perspective (L x) (m x, w x) with hG
  set Φ : α → ℝ := fun x => (1 / (2 * C)) * m x ^ q +
    C⁻¹ * (if 0 < m x then ‖w x‖ ^ ρ / m x ^ (ρ - 1) else 0) with hΦ
  have hgood_bound : ∀ᵐ x ∂μ, (0 ≤ m x ∧ (m x = 0 → w x = 0)) →
      ((Φ x - K : ℝ) : EReal) ≤ G x := by
    filter_upwards [hF, hL] with x hFx hLx hgood
    exact hK (F x) (L x) hFx hLx (m x) (w x) hgood.1 hgood.2
  have hbad : ∀ x, ¬ (0 ≤ m x ∧ (m x = 0 → w x = 0)) → G x = ⊤ := by
    intro x hx
    have hP : perspective (L x) (m x, w x) = ⊤ := by
      apply perspective_of_not_pos
      · intro hpos
        exact hx ⟨hpos.le, fun h => absurd h hpos.ne'⟩
      · intro h
        have h1 : m x = 0 := by simpa using congrArg Prod.fst h
        have h2 : w x = 0 := by simpa using congrArg Prod.snd h
        exact hx ⟨h1.ge, fun _ => h2⟩
    rw [hG]
    simp only [hP]
    exact EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)
  have hΦnn : ∀ x, 0 ≤ m x → 0 ≤ Φ x := by
    intro x hx
    simp only [hΦ]
    have h1 : 0 ≤ (1 / (2 * C)) * m x ^ q := by
      have := Real.rpow_nonneg hx q
      positivity
    have h2 : 0 ≤ C⁻¹ * (if 0 < m x then ‖w x‖ ^ ρ / m x ^ (ρ - 1) else 0) := by
      split_ifs with h
      · have := Real.rpow_nonneg hx (ρ - 1)
        have := Real.rpow_nonneg (norm_nonneg (w x)) ρ
        positivity
      · simp
    linarith
  -- the negative part of the action is bounded
  have hB : ∀ᵐ x ∂μ, (-G x).toENNReal ≤ ENNReal.ofReal K := by
    filter_upwards [hgood_bound] with x hx
    by_cases hg : 0 ≤ m x ∧ (m x = 0 → w x = 0)
    · have h1 := hx hg
      have h2 : ((-K : ℝ) : EReal) ≤ ((Φ x - K : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr (by linarith [hΦnn x hg.1])
      have h3 := EReal.neg_le_neg_iff.mpr (h2.trans h1)
      rw [← EReal.coe_neg, neg_neg] at h3
      exact (EReal.toENNReal_le_toENNReal h3).trans (by simp)
    · rw [hbad x hg]; simp
  have hKlt : ∫⁻ _, ENNReal.ofReal K ∂μ < ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)
  have hBlt : ∫⁻ x, (-G x).toENNReal ∂μ < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_ae hB) hKlt
  have hAlt : ∫⁻ x, (G x).toENNReal ∂μ < ⊤ := by
    by_contra hA
    have hA' : ∫⁻ x, (G x).toENNReal ∂μ = ⊤ := not_lt_top_iff.mp hA
    have : erealIntegral μ G = ⊤ := by
      unfold erealIntegral
      rw [hA', EReal.coe_ennreal_top, EReal.top_sub (by simpa using hBlt.ne)]
    rw [this] at hfinite
    exact lt_irrefl _ hfinite
  -- the exceptional set is null
  have hgoodN : ∀ᵐ x ∂μ, 0 ≤ m x ∧ (m x = 0 → w x = 0) := by
    set N : Set α := {x | ¬ (0 ≤ m x ∧ (m x = 0 → w x = 0))} with hN
    have hNmeas : MeasurableSet N := by
      have h1 : MeasurableSet {x | 0 ≤ m x} := measurableSet_le measurable_const hm
      have h2 : MeasurableSet {x | m x = 0 → w x = 0} := by
        have : {x | m x = 0 → w x = 0} = {x | m x = 0}ᶜ ∪ {x | w x = 0} := by
          ext x; simp [imp_iff_not_or]
        rw [this]
        exact (measurableSet_eq_fun hm measurable_const).compl.union
          (measurableSet_eq_fun hw measurable_const)
      exact (h1.inter h2).compl
    have hle : ∫⁻ x, N.indicator (fun _ => (⊤ : ℝ≥0∞)) x ∂μ ≤ ∫⁻ x, (G x).toENNReal ∂μ := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ N
      · rw [Set.indicator_of_mem hx, hbad x hx]; simp
      · rw [Set.indicator_of_notMem hx]; exact bot_le
    rw [lintegral_indicator_const hNmeas] at hle
    have hlt := lt_of_le_of_lt hle hAlt
    have : μ N = 0 := by
      by_contra hne
      rw [ENNReal.top_mul hne] at hlt
      exact lt_irrefl _ hlt
    rw [ae_iff]
    simpa [hN] using this
  -- integrability of the lower bound `Φ`
  have hΦint : Integrable Φ μ := by
    have hΦmeas : Measurable Φ := by
      simp only [hΦ]
      refine (Measurable.const_mul (hm.pow_const q) _).add (Measurable.const_mul ?_ _)
      refine Measurable.ite (measurableSet_lt measurable_const hm) ?_ measurable_const
      exact (hw.norm.pow_const ρ).div (hm.pow_const (ρ - 1))
    refine ⟨hΦmeas.aestronglyMeasurable, ?_⟩
    have hnn : 0 ≤ᵐ[μ] Φ := hgoodN.mono fun x hx => hΦnn x hx.1
    rw [hasFiniteIntegral_iff_ofReal hnn]
    have hle : ∀ᵐ x ∂μ, ENNReal.ofReal (Φ x) ≤ (G x).toENNReal + ENNReal.ofReal K := by
      filter_upwards [hgood_bound, hgoodN] with x hx hgood
      have h1 := hx hgood
      have h2 : ENNReal.ofReal (Φ x - K) ≤ (G x).toENNReal := by
        exact EReal.toENNReal_le_toENNReal h1
      calc ENNReal.ofReal (Φ x) = ENNReal.ofReal ((Φ x - K) + K) := by ring_nf
        _ ≤ ENNReal.ofReal (Φ x - K) + ENNReal.ofReal K := ENNReal.ofReal_add_le
        _ ≤ _ := by gcongr
    calc ∫⁻ x, ENNReal.ofReal (Φ x) ∂μ
        ≤ ∫⁻ x, ((G x).toENNReal + ENNReal.ofReal K) ∂μ := lintegral_mono_ae hle
      _ = ∫⁻ x, (G x).toENNReal ∂μ + ∫⁻ _, ENNReal.ofReal K ∂μ :=
          lintegral_add_right _ measurable_const
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hAlt, hKlt⟩
  -- decomposition of `Φ`
  set I : α → ℝ := fun x => if 0 < m x then ‖w x‖ ^ ρ / m x ^ (ρ - 1) else 0 with hI
  have hInn : ∀ x, 0 ≤ m x → 0 ≤ I x := by
    intro x hx
    simp only [hI]
    split_ifs with h
    · have := Real.rpow_nonneg hx (ρ - 1)
      have := Real.rpow_nonneg (norm_nonneg (w x)) ρ
      positivity
    · exact le_rfl
  have hImeas : Measurable I := by
    refine Measurable.ite (measurableSet_lt measurable_const hm) ?_ measurable_const
    exact (hw.norm.pow_const ρ).div (hm.pow_const (ρ - 1))
  have hΦI : ∀ x, Φ x = (1 / (2 * C)) * m x ^ q + C⁻¹ * I x := fun x => rfl
  have hIint : Integrable I μ := by
    refine Integrable.mono' (hΦint.const_mul C) hImeas.aestronglyMeasurable ?_
    filter_upwards [hgoodN] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hInn x hx.1)]
    change I x ≤ C * Φ x
    have h1 : 0 ≤ (1 / (2 * C)) * m x ^ q := by
      have := Real.rpow_nonneg hx.1 q
      positivity
    calc I x = C * (C⁻¹ * I x) := by field_simp
      _ ≤ C * Φ x := mul_le_mul_of_nonneg_left (by rw [hΦI x]; linarith) hC.le
  have hmqint : Integrable (fun x => m x ^ q) μ := by
    refine Integrable.mono' (hΦint.const_mul (2 * C)) (hm.pow_const q).aestronglyMeasurable ?_
    filter_upwards [hgoodN] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1 q)]
    change m x ^ q ≤ (2 * C) * Φ x
    have h1 : 0 ≤ C⁻¹ * I x := mul_nonneg (inv_nonneg.mpr hC.le) (hInn x hx.1)
    calc m x ^ q = (2 * C) * ((1 / (2 * C)) * m x ^ q) := by field_simp
      _ ≤ (2 * C) * Φ x :=
        mul_le_mul_of_nonneg_left (by rw [hΦI x]; linarith) (by positivity)
  have hq0 : ENNReal.ofReal q ≠ 0 := by
    simpa using (show 0 < q by linarith)
  have hβpos : 0 < q * ρ / (ρ + q - 1) := by
    have : 0 < ρ + q - 1 := by linarith
    positivity
  refine ⟨hgoodN, ?_, ?_, hIint⟩
  · rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable hq0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith)]
    refine hmqint.congr ?_
    filter_upwards [hgoodN] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  · rw [← integrable_norm_rpow_iff hw.aestronglyMeasurable (by simpa using hβpos)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hβpos.le]
    have hD : 0 < ρ + q - 1 := by linarith
    refine Integrable.mono' ((hIint.const_mul (q / (ρ + q - 1))).add
      (hmqint.const_mul ((ρ - 1) / (ρ + q - 1)))) (hw.norm.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hgoodN] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rcases hx.1.eq_or_lt with h0 | hpos
    · have hw0 := hx.2 h0.symm
      change ‖w x‖ ^ (q * ρ / (ρ + q - 1)) ≤
        q / (ρ + q - 1) * I x + (ρ - 1) / (ρ + q - 1) * m x ^ q
      rw [hw0, norm_zero, Real.zero_rpow hβpos.ne']
      exact add_nonneg (mul_nonneg (by positivity) (hInn x hx.1))
        (mul_nonneg (div_nonneg (by linarith) hD.le) (Real.rpow_nonneg hx.1 q))
    · have := flux_young (q := q) (ρ := ρ) hq hρ (norm_nonneg (w x)) hpos
      have hid : I x = ‖w x‖ ^ ρ * m x ^ (1 - ρ) := by
        simp only [hI, hpos, ↓reduceIte]
        rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le]; congr 2; ring
      change ‖w x‖ ^ (q * ρ / (ρ + q - 1)) ≤
        q / (ρ + q - 1) * I x + (ρ - 1) / (ρ + q - 1) * m x ^ q
      rw [hid]
      exact this

/-- **Finite action gives the paper's integrability** (`prop_regM`, paper lines 913–967, 1120),
for a.e. strongly measurable density `m` and flux `w` on a finite measure space.

If `F(x, s) ≥ C⁻¹ s^q - C` for `s ≥ 0` and `L(x, v) ≥ C⁻¹ ‖v‖^ρ - C`, and the extended integral of
`F(x, m) + P_{L(x)}(m, w)` is finite, then a.e. `m ≥ 0` and `w = 0` where `m = 0`, `m ∈ L^q`,
`w ∈ L^β` with `β = q ρ / (ρ + q - 1)`, and `‖w‖^ρ / m^(ρ-1)` is integrable on `{m > 0}`.
With `ρ = r'` this is the paper's `β = q r / (q r - q + 1)`. No measurability of `F`, `L` and no
integrability of `m` or `w` is assumed. -/
theorem finite_action_memLp (μ : Measure α) [IsFiniteMeasure μ]
    (F : α → ℝ → ℝ) (L : α → E → ℝ) (q ρ C : ℝ) (hq : 1 < q) (hρ : 1 < ρ) (hC : 0 < C)
    (hF : ∀ᵐ x ∂μ, ∀ s, 0 ≤ s → C⁻¹ * s ^ q - C ≤ F x s)
    (hL : ∀ᵐ x ∂μ, ∀ v, C⁻¹ * ‖v‖ ^ ρ - C ≤ L x v)
    (m : α → ℝ) (w : α → E) (hm : AEStronglyMeasurable m μ) (hw : AEStronglyMeasurable w μ)
    (hfinite : erealIntegral μ (fun x =>
      (F x (m x) : EReal) + perspective (L x) (m x, w x)) < ⊤) :
    (∀ᵐ x ∂μ, 0 ≤ m x ∧ (m x = 0 → w x = 0)) ∧
    MemLp m (ENNReal.ofReal q) μ ∧
    MemLp w (ENNReal.ofReal (q * ρ / (ρ + q - 1))) μ ∧
    Integrable (fun x => if 0 < m x then ‖w x‖ ^ ρ / (m x) ^ (ρ - 1) else 0) μ := by
  have hmm : m =ᵐ[μ] hm.mk m := hm.ae_eq_mk
  have hww : w =ᵐ[μ] hw.mk w := hw.ae_eq_mk
  have hfin' : erealIntegral μ (fun x =>
      (F x (hm.mk m x) : EReal) + perspective (L x) (hm.mk m x, hw.mk w x)) < ⊤ := by
    rw [← erealIntegral_congr_ae (μ := μ) (f := fun x =>
      (F x (m x) : EReal) + perspective (L x) (m x, w x)) (g := fun x =>
      (F x (hm.mk m x) : EReal) + perspective (L x) (hm.mk m x, hw.mk w x))
      (by filter_upwards [hmm, hww] with x h1 h2; rw [h1, h2])]
    exact hfinite
  obtain ⟨h1, h2, h3, h4⟩ := finite_action_memLp_of_measurable μ F L q ρ C hq hρ hC hF hL
    (hm.mk m) (hw.mk w) hm.stronglyMeasurable_mk.measurable hw.stronglyMeasurable_mk.measurable
    hfin'
  refine ⟨?_, h2.ae_eq hmm.symm, h3.ae_eq hww.symm, h4.congr ?_⟩
  · filter_upwards [h1, hmm, hww] with x hx e1 e2
    rw [e1, e2]; exact hx
  · filter_upwards [hmm, hww] with x e1 e2
    rw [e1, e2]

end Main

section Strict

variable {α : Type*} [MeasurableSpace α] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The action integrand is measurable for measurable density, flux and integrands. -/
theorem measurable_action (F : α → ℝ → ℝ) (L : α → E → ℝ)
    (hF : Measurable (Function.uncurry F)) (hL : Measurable (Function.uncurry L))
    (m : α → ℝ) (w : α → E) (hm : Measurable m) (hw : Measurable w) :
    Measurable (fun x => (F x (m x) : EReal) + perspective (L x) (m x, w x)) := by
  classical
  refine (measurable_coe_real_ereal.comp (hF.comp (measurable_id.prodMk hm))).add ?_
  have h1 : Measurable (fun x => ((m x * L x ((m x)⁻¹ • w x) : ℝ) : EReal)) :=
    measurable_coe_real_ereal.comp (hm.mul (hL.comp (measurable_id.prodMk (hm.inv.smul hw))))
  have h2 : Measurable (fun x => if (m x, w x) = (0 : ℝ × E) then (0 : EReal) else ⊤) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (hm.prodMk hw) (measurableSet_singleton (0 : ℝ × E))
  exact Measurable.ite (measurableSet_lt measurable_const hm) h1 h2

/-- A measurable extended-real function with an integrable real lower bound and finite extended
integral is a.e. finite, with integrable real part. -/
theorem ae_ne_top_integrable_of_erealIntegral_lt_top {μ : Measure α} (G : α → EReal)
    (hG : Measurable G) (b : α → ℝ) (hb : Integrable b μ) (hbound : ∀ᵐ x ∂μ, (b x : EReal) ≤ G x)
    (h : erealIntegral μ G < ⊤) :
    (∀ᵐ x ∂μ, G x ≠ ⊤) ∧ Integrable (fun x => (G x).toReal) μ := by
  have hB : ∫⁻ x, (-G x).toENNReal ∂μ < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hb.neg.lintegral_lt_top
    filter_upwards [hbound] with x hx
    have h3 := EReal.neg_le_neg_iff.mpr hx
    rw [← EReal.coe_neg] at h3
    exact EReal.toENNReal_le_toENNReal h3
  have hA : ∫⁻ x, (G x).toENNReal ∂μ < ⊤ := by
    by_contra hA
    have hA' : ∫⁻ x, (G x).toENNReal ∂μ = ⊤ := not_lt_top_iff.mp hA
    have : erealIntegral μ G = ⊤ := by
      unfold erealIntegral
      rw [hA', EReal.coe_ennreal_top, EReal.top_sub (by simpa using hB.ne)]
    rw [this] at h
    exact lt_irrefl _ h
  have hae : ∀ᵐ x ∂μ, G x ≠ ⊤ := by
    set N : Set α := {x | G x = ⊤} with hN
    have hNmeas : MeasurableSet N := hG (measurableSet_singleton ⊤)
    have hle : ∫⁻ x, N.indicator (fun _ => (⊤ : ℝ≥0∞)) x ∂μ ≤ ∫⁻ x, (G x).toENNReal ∂μ := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ N
      · rw [Set.indicator_of_mem hx]
        have : G x = ⊤ := hx
        simp [this]
      · rw [Set.indicator_of_notMem hx]; exact bot_le
    rw [lintegral_indicator_const hNmeas] at hle
    have hlt := lt_of_le_of_lt hle hA
    have : μ N = 0 := by
      by_contra hne
      rw [ENNReal.top_mul hne] at hlt
      exact lt_irrefl _ hlt
    rw [ae_iff]
    simpa [hN] using this
  refine ⟨hae, ?_⟩
  have hbR : ∀ᵐ x ∂μ, b x ≤ (G x).toReal := by
    filter_upwards [hbound, hae] with x hx hx'
    have := EReal.toReal_le_toReal hx (EReal.coe_ne_bot _) hx'
    simpa using this
  have hcoe : (fun x => ((G x).toReal : EReal)) =ᵐ[μ] G := by
    filter_upwards [hae, hbound] with x hx hx2
    have hbot : G x ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hx2
    exact EReal.coe_toReal hx hbot
  have h' : erealIntegral μ (fun x => ((G x).toReal : EReal)) < ⊤ := by
    rw [erealIntegral_congr_ae hcoe]; exact h
  exact (erealIntegral_coe_lt_top_iff _ b hG.ereal_toReal.aestronglyMeasurable hb hbR).mp h'

/-- The action integrand at a finite value is the sum of its real parts. -/
theorem action_toReal_of_ne_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F₀ : ℝ → ℝ) (L₀ : E → ℝ) (m : ℝ) (w : E)
    (h : (F₀ m : EReal) + perspective L₀ (m, w) ≠ ⊤) :
    perspective L₀ (m, w) < ⊤ ∧
      ((F₀ m : EReal) + perspective L₀ (m, w)).toReal = F₀ m + (perspective L₀ (m, w)).toReal := by
  have hP : perspective L₀ (m, w) < ⊤ := by
    by_contra hP
    have : perspective L₀ (m, w) = ⊤ := not_lt_top_iff.mp hP
    rw [this, EReal.coe_add_top] at h
    exact h rfl
  refine ⟨hP, ?_⟩
  conv_lhs => rw [perspective_eq_coe L₀ hP]
  rw [← EReal.coe_add, EReal.toReal_coe]

/-- **Strict convexity of the action after integration** (paper lines 1275–1287, `dualityB`).
For strictly convex `F(x, ·)` on `[0, ∞)` and `L(x, ·)`, a common integrable lower bound, and two
finite actions whose pairs `(m, w)` differ on a set of positive measure, the action at a strict
convex combination is strictly below the combination of the actions. The perspective alone does not
suffice (it is positively homogeneous); strictness comes from `F` where the densities differ and
from `L` where equal positive densities carry different fluxes. -/
theorem action_strict_integral_of_measurable (μ : Measure α)
    (F : α → ℝ → ℝ) (L : α → E → ℝ)
    (hFmeas : Measurable (Function.uncurry F)) (hLmeas : Measurable (Function.uncurry L))
    (hF : ∀ᵐ x ∂μ, StrictConvexOn ℝ (Ici 0) (F x))
    (hL : ∀ᵐ x ∂μ, StrictConvexOn ℝ univ (L x))
    (b : α → ℝ) (hb : Integrable b μ)
    (hbound : ∀ᵐ x ∂μ, ∀ z : ℝ × E,
      (b x : EReal) ≤ (F x z.1 : EReal) + perspective (L x) z)
    (m₀ m₁ : α → ℝ) (w₀ w₁ : α → E)
    (hm₀ : Measurable m₀) (hm₁ : Measurable m₁) (hw₀ : Measurable w₀) (hw₁ : Measurable w₁)
    (hfinite₀ : erealIntegral μ (fun x =>
      (F x (m₀ x) : EReal) + perspective (L x) (m₀ x, w₀ x)) < ⊤)
    (hfinite₁ : erealIntegral μ (fun x =>
      (F x (m₁ x) : EReal) + perspective (L x) (m₁ x, w₁ x)) < ⊤)
    (hne : ¬ ∀ᵐ x ∂μ, m₀ x = m₁ x ∧ w₀ x = w₁ x)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    erealIntegral μ (fun x =>
      (F x ((1 - t) * m₀ x + t * m₁ x) : EReal) +
      perspective (L x) ((1 - t) * m₀ x + t * m₁ x, (1 - t) • w₀ x + t • w₁ x)) <
    (((1 - t) * (erealIntegral μ (fun x =>
        (F x (m₀ x) : EReal) + perspective (L x) (m₀ x, w₀ x))).toReal +
      t * (erealIntegral μ (fun x =>
        (F x (m₁ x) : EReal) + perspective (L x) (m₁ x, w₁ x))).toReal : ℝ) : EReal) := by
  have ha : 0 < 1 - t := by linarith
  have hab : (1 - t) + t = 1 := by ring
  set mt : α → ℝ := fun x => (1 - t) * m₀ x + t * m₁ x with hmt
  set wt : α → E := fun x => (1 - t) • w₀ x + t • w₁ x with hwt
  have hmtm : Measurable mt := (hm₀.const_mul _).add (hm₁.const_mul _)
  have hwtm : Measurable wt := (hw₀.const_smul _).add (hw₁.const_smul _)
  set G₀ : α → EReal := fun x => (F x (m₀ x) : EReal) + perspective (L x) (m₀ x, w₀ x) with hG₀
  set G₁ : α → EReal := fun x => (F x (m₁ x) : EReal) + perspective (L x) (m₁ x, w₁ x) with hG₁
  set Gt : α → EReal := fun x => (F x (mt x) : EReal) + perspective (L x) (mt x, wt x) with hGt
  have hG₀m : Measurable G₀ := measurable_action F L hFmeas hLmeas m₀ w₀ hm₀ hw₀
  have hG₁m : Measurable G₁ := measurable_action F L hFmeas hLmeas m₁ w₁ hm₁ hw₁
  have hGtm : Measurable Gt := measurable_action F L hFmeas hLmeas mt wt hmtm hwtm
  have hb₀ : ∀ᵐ x ∂μ, (b x : EReal) ≤ G₀ x := hbound.mono fun x hx => hx (m₀ x, w₀ x)
  have hb₁ : ∀ᵐ x ∂μ, (b x : EReal) ≤ G₁ x := hbound.mono fun x hx => hx (m₁ x, w₁ x)
  have hbt : ∀ᵐ x ∂μ, (b x : EReal) ≤ Gt x := hbound.mono fun x hx => hx (mt x, wt x)
  obtain ⟨hae₀, hint₀⟩ := ae_ne_top_integrable_of_erealIntegral_lt_top G₀ hG₀m b hb hb₀ hfinite₀
  obtain ⟨hae₁, hint₁⟩ := ae_ne_top_integrable_of_erealIntegral_lt_top G₁ hG₁m b hb hb₁ hfinite₁
  set g₀ : α → ℝ := fun x => (G₀ x).toReal with hg₀
  set g₁ : α → ℝ := fun x => (G₁ x).toReal with hg₁
  set gt : α → ℝ := fun x => (Gt x).toReal with hgt
  -- pointwise strict convexity
  have hpt : ∀ᵐ x ∂μ, gt x ≤ (1 - t) * g₀ x + t * g₁ x ∧
      (¬ (m₀ x = m₁ x ∧ w₀ x = w₁ x) → gt x < (1 - t) * g₀ x + t * g₁ x) ∧ Gt x ≠ ⊤ := by
    filter_upwards [hF, hL, hae₀, hae₁] with x hFx hLx h0 h1
    obtain ⟨hP0, e0⟩ := action_toReal_of_ne_top (F x) (L x) (m₀ x) (w₀ x) h0
    obtain ⟨hP1, e1⟩ := action_toReal_of_ne_top (F x) (L x) (m₁ x) (w₁ x) h1
    have hdom := (convex_perspective_domain (L x))
    have hPt : perspective (L x) (mt x, wt x) < ⊤ := by
      have := hdom hP0 hP1 ha.le ht.le hab
      simpa [hmt, hwt, Prod.smul_def] using this
    have hGt_ne : Gt x ≠ ⊤ := by
      change (F x (mt x) : EReal) + perspective (L x) (mt x, wt x) ≠ ⊤
      rw [perspective_eq_coe (L x) hPt, ← EReal.coe_add]
      exact EReal.coe_ne_top _
    obtain ⟨_, et⟩ := action_toReal_of_ne_top (F x) (L x) (mt x) (wt x) hGt_ne
    have hsc := perspective_add_strictConvex (L x) (F x) hLx hFx
    have hcomb : (1 - t) • ((m₀ x, w₀ x) : ℝ × E) + t • ((m₁ x, w₁ x) : ℝ × E) = (mt x, wt x) := by
      simp [hmt, hwt, Prod.smul_def]
    have hle := hsc.convexOn.2 hP0 hP1 ha.le ht.le hab
    rw [hcomb] at hle
    simp only [smul_eq_mul] at hle
    refine ⟨?_, ?_, hGt_ne⟩
    · change (Gt x).toReal ≤ (1 - t) * (G₀ x).toReal + t * (G₁ x).toReal
      rw [et, e0, e1]
      simp only [hmt, hwt] at hle ⊢
      linarith
    · intro hne'
      have hlt := hsc.2 (x := (m₀ x, w₀ x)) (y := (m₁ x, w₁ x)) hP0 hP1
        (fun h => hne' ⟨by simpa using congrArg Prod.fst h, by simpa using congrArg Prod.snd h⟩)
        ha ht hab
      rw [hcomb] at hlt
      simp only [smul_eq_mul] at hlt
      change (Gt x).toReal < (1 - t) * (G₀ x).toReal + t * (G₁ x).toReal
      rw [et, e0, e1]
      simp only [hmt, hwt] at hlt ⊢
      linarith
  have hchord : Integrable (fun x => (1 - t) * g₀ x + t * g₁ x) μ :=
    (hint₀.const_mul _).add (hint₁.const_mul _)
  have hgtint : Integrable gt μ := by
    refine Integrable.mono' (hb.norm.add hchord.norm) hGtm.ereal_toReal.aestronglyMeasurable ?_
    filter_upwards [hpt, hbt] with x hx hbx
    have hlow : b x ≤ gt x := by
      have := EReal.toReal_le_toReal hbx (EReal.coe_ne_bot _) hx.2.2
      simpa using this
    rw [Real.norm_eq_abs, abs_le]
    simp only [Pi.add_apply]
    constructor
    · linarith [neg_abs_le (b x), le_abs_self ((1 - t) * g₀ x + t * g₁ x),
        abs_nonneg ((1 - t) * g₀ x + t * g₁ x), neg_abs_le ((1 - t) * g₀ x + t * g₁ x),
        norm_nonneg (b x), Real.norm_eq_abs (b x), Real.norm_eq_abs ((1 - t) * g₀ x + t * g₁ x)]
    · linarith [le_abs_self ((1 - t) * g₀ x + t * g₁ x), hx.1, norm_nonneg (b x),
        Real.norm_eq_abs ((1 - t) * g₀ x + t * g₁ x)]
  -- the integral gap is positive
  have hgap : (∫ x, gt x ∂μ) < (1 - t) * ∫ x, g₀ x ∂μ + t * ∫ x, g₁ x ∂μ := by
    set h : α → ℝ := fun x => (1 - t) * g₀ x + t * g₁ x - gt x with hh
    have hhint : Integrable h μ := hchord.sub hgtint
    have hhnn : 0 ≤ᵐ[μ] h := hpt.mono fun x hx => by
      simp only [hh, Pi.zero_apply]; linarith [hx.1]
    have hpos : 0 < ∫ x, h x ∂μ := by
      rw [integral_pos_iff_support_of_nonneg_ae hhnn hhint]
      have hS : μ {x | ¬ (m₀ x = m₁ x ∧ w₀ x = w₁ x)} ≠ 0 := by
        intro h0; exact hne (by rwa [ae_iff])
      refine lt_of_lt_of_le (pos_iff_ne_zero.mpr hS) (measure_mono_ae ?_)
      filter_upwards [hpt] with x hx hxS
      have := hx.2.1 hxS
      simp only [Function.mem_support, hh]
      linarith
    have : ∫ x, h x ∂μ = (1 - t) * ∫ x, g₀ x ∂μ + t * ∫ x, g₁ x ∂μ - ∫ x, gt x ∂μ := by
      simp only [hh]
      rw [integral_sub hchord hgtint,
        integral_add (hint₀.const_mul _) (hint₁.const_mul _), integral_const_mul,
        integral_const_mul]
    linarith
  -- conclude in the extended reals
  have hcoe : ∀ (G : α → EReal) (hG : ∀ᵐ x ∂μ, G x ≠ ⊤) (hbd : ∀ᵐ x ∂μ, (b x : EReal) ≤ G x),
      (fun x => ((G x).toReal : EReal)) =ᵐ[μ] G := by
    intro G hG hbd
    filter_upwards [hG, hbd] with x hx hx2
    exact EReal.coe_toReal hx (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hx2)
  have hGt_ae : ∀ᵐ x ∂μ, Gt x ≠ ⊤ := hpt.mono fun x hx => hx.2.2
  have e0 : erealIntegral μ G₀ = ((∫ x, g₀ x ∂μ : ℝ) : EReal) := by
    rw [← erealIntegral_congr_ae (hcoe G₀ hae₀ hb₀), erealIntegral_coe_eq _ hint₀]
  have e1 : erealIntegral μ G₁ = ((∫ x, g₁ x ∂μ : ℝ) : EReal) := by
    rw [← erealIntegral_congr_ae (hcoe G₁ hae₁ hb₁), erealIntegral_coe_eq _ hint₁]
  have et : erealIntegral μ Gt = ((∫ x, gt x ∂μ : ℝ) : EReal) := by
    rw [← erealIntegral_congr_ae (hcoe Gt hGt_ae hbt), erealIntegral_coe_eq _ hgtint]
  change erealIntegral μ Gt < _
  rw [et, e0, e1, EReal.toReal_coe, EReal.toReal_coe, EReal.coe_lt_coe_iff]
  exact hgap

/-- **Strict convexity of the action after integration**, for a.e. strongly measurable density
and flux (the form of the plan's `action_strict_integral`; see
`action_strict_integral_of_measurable`). -/
theorem action_strict_integral (μ : Measure α)
    (F : α → ℝ → ℝ) (L : α → E → ℝ)
    (hFmeas : Measurable (Function.uncurry F)) (hLmeas : Measurable (Function.uncurry L))
    (hF : ∀ᵐ x ∂μ, StrictConvexOn ℝ (Ici 0) (F x))
    (hL : ∀ᵐ x ∂μ, StrictConvexOn ℝ univ (L x))
    (b : α → ℝ) (hb : Integrable b μ)
    (hbound : ∀ᵐ x ∂μ, ∀ z : ℝ × E,
      (b x : EReal) ≤ (F x z.1 : EReal) + perspective (L x) z)
    (m₀ m₁ : α → ℝ) (w₀ w₁ : α → E)
    (hm₀ : AEStronglyMeasurable m₀ μ) (hm₁ : AEStronglyMeasurable m₁ μ)
    (hw₀ : AEStronglyMeasurable w₀ μ) (hw₁ : AEStronglyMeasurable w₁ μ)
    (hfinite₀ : erealIntegral μ (fun x =>
      (F x (m₀ x) : EReal) + perspective (L x) (m₀ x, w₀ x)) < ⊤)
    (hfinite₁ : erealIntegral μ (fun x =>
      (F x (m₁ x) : EReal) + perspective (L x) (m₁ x, w₁ x)) < ⊤)
    (hne : ¬ ∀ᵐ x ∂μ, m₀ x = m₁ x ∧ w₀ x = w₁ x)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    erealIntegral μ (fun x =>
      (F x ((1 - t) * m₀ x + t * m₁ x) : EReal) +
      perspective (L x) ((1 - t) * m₀ x + t * m₁ x, (1 - t) • w₀ x + t • w₁ x)) <
    (((1 - t) * (erealIntegral μ (fun x =>
        (F x (m₀ x) : EReal) + perspective (L x) (m₀ x, w₀ x))).toReal +
      t * (erealIntegral μ (fun x =>
        (F x (m₁ x) : EReal) + perspective (L x) (m₁ x, w₁ x))).toReal : ℝ) : EReal) := by
  have e0 : m₀ =ᵐ[μ] hm₀.mk m₀ := hm₀.ae_eq_mk
  have e1 : m₁ =ᵐ[μ] hm₁.mk m₁ := hm₁.ae_eq_mk
  have f0 : w₀ =ᵐ[μ] hw₀.mk w₀ := hw₀.ae_eq_mk
  have f1 : w₁ =ᵐ[μ] hw₁.mk w₁ := hw₁.ae_eq_mk
  have key : ∀ (m m' : α → ℝ) (w w' : α → E), m =ᵐ[μ] m' → w =ᵐ[μ] w' →
      erealIntegral μ (fun x => (F x (m x) : EReal) + perspective (L x) (m x, w x)) =
        erealIntegral μ (fun x => (F x (m' x) : EReal) + perspective (L x) (m' x, w' x)) := by
    intro m m' w w' hm hw
    exact erealIntegral_congr_ae (by filter_upwards [hm, hw] with x h1 h2; rw [h1, h2])
  have kt : erealIntegral μ (fun x => (F x ((1 - t) * m₀ x + t * m₁ x) : EReal) +
      perspective (L x) ((1 - t) * m₀ x + t * m₁ x, (1 - t) • w₀ x + t • w₁ x)) =
      erealIntegral μ (fun x => (F x ((1 - t) * hm₀.mk m₀ x + t * hm₁.mk m₁ x) : EReal) +
      perspective (L x) ((1 - t) * hm₀.mk m₀ x + t * hm₁.mk m₁ x,
        (1 - t) • hw₀.mk w₀ x + t • hw₁.mk w₁ x)) :=
    erealIntegral_congr_ae (by
      filter_upwards [e0, e1, f0, f1] with x a1 a2 a3 a4
      rw [a1, a2, a3, a4])
  rw [kt, key _ _ _ _ e0 f0, key _ _ _ _ e1 f1]
  refine action_strict_integral_of_measurable μ F L hFmeas hLmeas hF hL b hb hbound
    (hm₀.mk m₀) (hm₁.mk m₁) (hw₀.mk w₀) (hw₁.mk w₁)
    hm₀.stronglyMeasurable_mk.measurable hm₁.stronglyMeasurable_mk.measurable
    hw₀.stronglyMeasurable_mk.measurable hw₁.stronglyMeasurable_mk.measurable
    (by rw [← key _ _ _ _ e0 f0]; exact hfinite₀) (by rw [← key _ _ _ _ e1 f1]; exact hfinite₁)
    ?_ t ht ht'
  intro h
  apply hne
  filter_upwards [h, e0, e1, f0, f1] with x hx a1 a2 a3 a4
  rw [a1, a2, a3, a4]; exact hx

end Strict

end AnalysisBase.Convex
