/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Pointwise consequences of the basic power growth assumption

`main.tex` lines 626–636 state two consequences of Assumptions `onH.monotone` and
`onH.powergrowth` without proof, referring to Ferreira–Gomes–Üçer, Lemma 2.11 and Remark 2.12:
the upper bound `res:H.upper.simple` on `H`, and the lower bound `dphdotp-minus-h.lower.bound` on
the Lagrangian `D_pH · p - H`. The paper says the proofs are "Fundamental Theorem of Calculus
identities followed by Young's inequality estimates". They are proved here, for one fixed value
of `(z, m)`, with `M = m^(β-1)` and `V` as real parameters, so that the constants depend on `α`
and `C` only.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.GomesUcer2026

noncomputable section

/-- Young's inequality with a small weight on the conjugate power. -/
theorem young_eps {p q : ℝ} (hpq : p.HolderConjugate q) {θ : ℝ} (hθ : 0 < θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * b ≤ θ * b ^ q + c * a ^ p := by
  have hq : 0 < q := hpq.symm.pos
  have hp : 0 < p := hpq.pos
  set μ : ℝ := (θ * q) ^ (1 / q) with hμ
  have hμpos : 0 < μ := Real.rpow_pos_of_pos (mul_pos hθ hq) _
  have hμq : μ ^ q = θ * q := by
    rw [hμ, ← Real.rpow_mul (mul_pos hθ hq).le, one_div_mul_cancel hq.ne', Real.rpow_one]
  refine ⟨μ ^ (-p) / p, div_pos (Real.rpow_pos_of_pos hμpos _) hp, fun a b ha hb => ?_⟩
  have h := Real.young_inequality_of_nonneg (div_nonneg ha hμpos.le)
    (mul_nonneg hμpos.le hb) hpq
  have e1 : a / μ * (μ * b) = a * b := by field_simp
  have e2 : (μ * b) ^ q / q = θ * b ^ q := by
    rw [Real.mul_rpow hμpos.le hb, hμq]
    field_simp
  have e3 : (a / μ) ^ p / p = μ ^ (-p) / p * a ^ p := by
    rw [Real.div_rpow ha hμpos.le, Real.rpow_neg hμpos.le]
    ring
  rw [e1, e2, e3] at h
  linarith [h]

section Gradient

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Fundamental theorem of calculus along a ray: the derivative of `s ↦ f (s • p)`. -/
theorem hasDerivAt_ray {f : F → ℝ} {G : F → F} (hG : ∀ p, HasGradientAt f (G p) p)
    (p : F) (s : ℝ) :
    HasDerivAt (fun s : ℝ => f (s • p)) (inner ℝ (G (s • p)) p) s := by
  have h1 : HasDerivAt (fun s : ℝ => s • p) p s := by
    simpa using (hasDerivAt_id s).smul_const p
  have h2 := (hG (s • p)).hasFDerivAt.comp_hasDerivAt s h1
  exact HasDerivAt.congr_deriv h2 (by simp)

theorem continuous_inner_ray {G : F → F} (hGc : Continuous G) (p : F) :
    Continuous fun s : ℝ => inner ℝ (G (s • p)) p :=
  (hGc.comp (continuous_id.smul continuous_const)).inner continuous_const

/-- Increment of `f` along the segment `[θ p, p]`. -/
theorem sub_eq_integral_ray {f : F → ℝ} {G : F → F} (hG : ∀ p, HasGradientAt f (G p) p)
    (hGc : Continuous G) (p : F) (a b : ℝ) :
    f (b • p) - f (a • p) = ∫ s in a..b, inner ℝ (G (s • p)) p := by
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_ray hG p s) ?_
  exact (continuous_inner_ray hGc p).intervalIntegrable _ _

/-- The paper's `res:H.upper.simple`: `H(p) ≤ C₁ (|p|^α + V) - m^(β-1)/C₁`. -/
theorem upper_from_gradient {α : ℝ} (hα : 1 < α) {C : ℝ} (hC : 0 < C) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (f : F → ℝ) (G : F → F) (M V : ℝ), 0 ≤ M → 0 ≤ V →
      (∀ p, HasGradientAt f (G p) p) → Continuous G →
      (∀ p, ‖G p‖ ≤ C * (‖p‖ ^ (α - 1) + M ^ ((α - 1) / α) + V ^ ((α - 1) / α))) →
      f 0 ≤ -M / C + C * V → ∀ p, f p ≤ C₁ * (‖p‖ ^ α + V) - M / C₁ := by
  have hpq : α.HolderConjugate α.conjExponent := Real.HolderConjugate.conjExponent hα
  have hq : α.conjExponent = α / (α - 1) := rfl
  obtain ⟨c₁, hc₁, hY₁⟩ := young_eps hpq (θ := 1 / (2 * C ^ 2)) (by positivity)
  obtain ⟨c₂, hc₂, hY₂⟩ := young_eps hpq (θ := 1) one_pos
  refine ⟨max (2 * C) (C + C * c₁ + C * c₂ + C), lt_max_of_lt_left (by positivity),
    fun f G M V hM hV hG hGc hbd h0 p => ?_⟩
  have hnorm := norm_nonneg p
  set N : ℝ := M ^ ((α - 1) / α) with hN
  set W : ℝ := V ^ ((α - 1) / α) with hW
  have hN0 : 0 ≤ N := Real.rpow_nonneg hM _
  have hW0 : 0 ≤ W := Real.rpow_nonneg hV _
  have hNq : N ^ α.conjExponent = M := by
    rw [hN, ← Real.rpow_mul hM, hq]
    have : (α - 1) / α * (α / (α - 1)) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hWq : W ^ α.conjExponent = V := by
    rw [hW, ← Real.rpow_mul hV, hq]
    have : (α - 1) / α * (α / (α - 1)) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hyN := hY₁ ‖p‖ N hnorm hN0
  have hyW := hY₂ ‖p‖ W hnorm hW0
  rw [hNq] at hyN
  rw [hWq] at hyW
  -- the integral bound
  have hint : f p - f 0 ≤ ‖p‖ * (C * (‖p‖ ^ (α - 1) + N + W)) := by
    have h := sub_eq_integral_ray hG hGc p 0 1
    simp only [one_smul, zero_smul] at h
    rw [h]
    have hle : ∫ s in (0 : ℝ)..1, inner ℝ (G (s • p)) p ≤
        ∫ s in (0 : ℝ)..1, ‖p‖ * (C * (‖p‖ ^ (α - 1) + N + W)) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuous_inner_ray hGc p).intervalIntegrable _ _) intervalIntegrable_const
        fun s hs => ?_
      calc inner ℝ (G (s • p)) p ≤ ‖G (s • p)‖ * ‖p‖ := real_inner_le_norm _ _
        _ ≤ C * (‖s • p‖ ^ (α - 1) + N + W) * ‖p‖ :=
            mul_le_mul_of_nonneg_right (hbd _) hnorm
        _ ≤ C * (‖p‖ ^ (α - 1) + N + W) * ‖p‖ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le) hnorm
            have : ‖s • p‖ ≤ ‖p‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
              exact mul_le_of_le_one_left hnorm hs.2
            have := Real.rpow_le_rpow (norm_nonneg _) this (by linarith : 0 ≤ α - 1)
            linarith
        _ = ‖p‖ * (C * (‖p‖ ^ (α - 1) + N + W)) := by ring
    simpa using hle
  have hpow : ‖p‖ * ‖p‖ ^ (α - 1) = ‖p‖ ^ α := by
    rcases hnorm.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith : α ≠ 0)]; simp
    · rw [← Real.rpow_one_add' hnorm (by linarith)]
      congr 1; ring
  have hmax1 : 2 * C ≤ max (2 * C) (C + C * c₁ + C * c₂ + C) := le_max_left _ _
  have hmax2 : C + C * c₁ + C * c₂ + C ≤ max (2 * C) (C + C * c₁ + C * c₂ + C) := le_max_right _ _
  set K := max (2 * C) (C + C * c₁ + C * c₂ + C) with hK
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) hmax1
  have hMK : M / K ≤ M / (2 * C) := div_le_div_of_nonneg_left hM (by positivity) hmax1
  have hαp : 0 ≤ ‖p‖ ^ α := Real.rpow_nonneg hnorm _
  have e1 : C * (‖p‖ * N) ≤ M / (2 * C) + C * c₁ * ‖p‖ ^ α := by
    have := mul_le_mul_of_nonneg_left hyN hC.le
    have e : C * (1 / (2 * C ^ 2) * M) = M / (2 * C) := by field_simp
    linarith
  have e2 : C * (‖p‖ * W) ≤ C * V + C * c₂ * ‖p‖ ^ α := by
    have := mul_le_mul_of_nonneg_left hyW hC.le
    linarith
  have hexpand : ‖p‖ * (C * (‖p‖ ^ (α - 1) + N + W)) =
      C * ‖p‖ ^ α + C * (‖p‖ * N) + C * (‖p‖ * W) := by
    rw [← hpow]; ring
  have hMC : M / C = 2 * (M / (2 * C)) := by field_simp
  have hMC' : -M / C = -(M / C) := by ring
  have h3 := mul_nonneg (sub_nonneg.2 hmax2) hαp
  have h4 := mul_nonneg (sub_nonneg.2 hmax1) hV
  have h5 : C * c₁ * ‖p‖ ^ α = (C * c₁) * ‖p‖ ^ α := rfl
  have h6 := mul_nonneg hC.le hαp
  linarith [h0, hint, hexpand, e1, e2, hMK, h3, h4, hMC, hMC', h6]


/-- The paper's `dphdotp-minus-h.lower.bound`:
`D_pH · p - H ≥ (|p|^α + m^(β-1))/C₂ - C₂ V`, for `m > 0` (monotonicity in `p` at fixed `m`). -/
theorem lagrangian_lower_of_gradient {α : ℝ} (hα : 1 < α) {C : ℝ} (hC : 0 < C) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (f : F → ℝ) (G : F → F) (M V : ℝ), 0 ≤ M → 0 ≤ V →
      (∀ p, HasGradientAt f (G p) p) → Continuous G →
      (∀ p₁ p₂, 0 ≤ inner ℝ (G p₁ - G p₂) (p₁ - p₂)) →
      (∀ p, ‖G p‖ ≤ C * (‖p‖ ^ (α - 1) + M ^ ((α - 1) / α) + V ^ ((α - 1) / α))) →
      f 0 ≤ -M / C + C * V → (∀ p, ‖p‖ ^ α / C - C * (M + V) ≤ f p) →
      ∀ p, ‖p‖ ^ α / C₂ + M / C₂ - C₂ * V ≤ inner ℝ (G p) p - f p := by
  obtain ⟨C₁, hC₁, hup⟩ := upper_from_gradient (F := F) hα hC
  -- the interpolation parameter
  set κ : ℝ := 1 / (2 * C * C₁) with hκ
  have hκpos : 0 < κ := by positivity
  set θ : ℝ := min (1 / 2) (min κ (κ ^ (1 / (α - 1)))) with hθ
  have hθpos : 0 < θ := lt_min (by norm_num)
    (lt_min hκpos (Real.rpow_pos_of_pos hκpos _))
  have hθhalf : θ ≤ 1 / 2 := min_le_left _ _
  have hθκ : θ ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
  have hθκ' : θ ≤ κ ^ (1 / (α - 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hθα1 : θ ^ (α - 1) ≤ κ := by
    calc θ ^ (α - 1) ≤ (κ ^ (1 / (α - 1))) ^ (α - 1) :=
          Real.rpow_le_rpow hθpos.le hθκ' (by linarith)
      _ = κ := by
        rw [← Real.rpow_mul hκpos.le, one_div_mul_cancel (by linarith), Real.rpow_one]
  have hθα : θ ^ α = θ * θ ^ (α - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hθpos.ne']
    congr 1; ring
  have hc1 : C₁ * θ ^ (α - 1) ≤ 1 / (2 * C) := by
    calc C₁ * θ ^ (α - 1) ≤ C₁ * κ := mul_le_mul_of_nonneg_left hθα1 hC₁.le
      _ = 1 / (2 * C) := by rw [hκ]; field_simp
  have hc2 : θ * C ≤ 1 / (2 * C₁) := by
    calc θ * C ≤ κ * C := mul_le_mul_of_nonneg_right hθκ hC.le
      _ = 1 / (2 * C₁) := by rw [hκ]; field_simp
  refine ⟨max (max (2 * C / θ) (2 * C₁)) (2 * (θ * C + C₁) + 1), by positivity,
    fun f G M V hM hV hG hGc hmon hbd h0 hlow p => ?_⟩
  set K := max (max (2 * C / θ) (2 * C₁)) (2 * (θ * C + C₁) + 1) with hK
  have hnorm := norm_nonneg p
  have hα' : 0 ≤ ‖p‖ ^ α := Real.rpow_nonneg hnorm _
  -- monotonicity of the radial derivative
  have hrad : ∀ s ∈ Icc θ 1, inner ℝ (G (s • p)) p ≤ inner ℝ (G p) p := by
    intro s hs
    rcases hs.2.eq_or_lt with h1 | h1
    · rw [h1, one_smul]
    · have h := hmon (s • p) p
      have e : s • p - p = (s - 1) • p := by rw [sub_smul, one_smul]
      rw [e, inner_smul_right, inner_sub_left] at h
      by_contra hcon
      have hcon' : 0 < inner ℝ (G (s • p)) p - inner ℝ (G p) p := by linarith [not_le.1 hcon]
      have : 0 < (1 - s) * (inner ℝ (G (s • p)) p - inner ℝ (G p) p) :=
        mul_pos (by linarith) hcon'
      nlinarith
  have hinc : f p - f (θ • p) ≤ (1 - θ) * inner ℝ (G p) p := by
    have h := sub_eq_integral_ray hG hGc p θ 1
    simp only [one_smul] at h
    rw [h]
    have hle : ∫ s in θ..1, inner ℝ (G (s • p)) p ≤ ∫ s in θ..1, inner ℝ (G p) p := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuous_inner_ray hGc p).intervalIntegrable _ _) intervalIntegrable_const
        fun s hs => hrad s hs
    simpa using hle
  have hup' := hup f G M V hM hV hG hGc hbd h0 (θ • p)
  have hnθ : ‖θ • p‖ ^ α = θ ^ α * ‖p‖ ^ α := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθpos, Real.mul_rpow hθpos.le hnorm]
  rw [hnθ] at hup'
  have hlowp := hlow p
  -- numerator estimate: θ f(p) - f(θ p) ≥ P - Q
  have hCα : 0 ≤ C * (‖p‖ ^ α / C) := by positivity
  have hN1 : θ * (‖p‖ ^ α / C - C * (M + V)) - (C₁ * (θ ^ α * ‖p‖ ^ α + V) - M / C₁)
      ≤ θ * f p - f (θ • p) := by
    have := mul_le_mul_of_nonneg_left hlowp hθpos.le
    linarith
  have hP1 : C₁ * (θ ^ α * ‖p‖ ^ α) ≤ θ / (2 * C) * ‖p‖ ^ α := by
    rw [hθα]
    have := mul_le_mul_of_nonneg_right hc1 (mul_nonneg hθpos.le hα')
    calc C₁ * (θ * θ ^ (α - 1) * ‖p‖ ^ α) = (C₁ * θ ^ (α - 1)) * (θ * ‖p‖ ^ α) := by ring
      _ ≤ 1 / (2 * C) * (θ * ‖p‖ ^ α) := mul_le_mul_of_nonneg_right hc1 (mul_nonneg hθpos.le hα')
      _ = θ / (2 * C) * ‖p‖ ^ α := by ring
  have hP2 : θ * C * M ≤ M / (2 * C₁) := by
    calc θ * C * M ≤ 1 / (2 * C₁) * M := mul_le_mul_of_nonneg_right hc2 hM
      _ = M / (2 * C₁) := by ring
  -- the numerator
  have hnum : θ / (2 * C) * ‖p‖ ^ α + M / (2 * C₁) - (θ * C + C₁) * V ≤
      θ * f p - f (θ • p) := by
    have e : θ * (‖p‖ ^ α / C) = θ / C * ‖p‖ ^ α := by ring
    have e2 : θ / C * ‖p‖ ^ α = 2 * (θ / (2 * C) * ‖p‖ ^ α) := by field_simp
    have e3 : M / C₁ = 2 * (M / (2 * C₁)) := by field_simp
    linarith [hN1, hP1, hP2, e, e2, e3]
  -- divide by `1 - θ`
  have hθ1 : 0 < 1 - θ := by linarith
  have hfin : (θ * f p - f (θ • p)) ≤ (1 - θ) * (inner ℝ (G p) p - f p) := by linarith [hinc]
  have hKθ : 2 * C / θ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK₁ : 2 * C₁ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK₂ : 2 * (θ * C + C₁) + 1 ≤ K := le_max_right _ _
  have hKpos : 0 < K := by
    have : 0 < 2 * (θ * C + C₁) + 1 := by positivity
    linarith
  set R := inner ℝ (G p) p - f p with hR
  set P := θ / (2 * C) * ‖p‖ ^ α + M / (2 * C₁) with hP
  set Q := (θ * C + C₁) * V with hQ
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hR1 : P - Q ≤ R * (1 - θ) := by linarith
  have hR2 : (P - 2 * Q) * (1 - θ) ≤ P - Q := by
    have := mul_nonneg hθpos.le hP0
    have := mul_nonneg hQ0 (by linarith : (0 : ℝ) ≤ 1 - 2 * θ)
    linarith
  have hR3 : P - 2 * Q ≤ R := by
    have : (P - 2 * Q) * (1 - θ) ≤ R * (1 - θ) := hR2.trans hR1
    exact le_of_mul_le_mul_right this hθ1
  have hKa : 1 / K ≤ θ / (2 * C) := by
    rw [div_le_div_iff₀ hKpos (by positivity)]
    have := (div_le_iff₀ hθpos).1 hKθ
    linarith
  have hKb : 1 / K ≤ 1 / (2 * C₁) := one_div_le_one_div_of_le (by positivity) hK₁
  have hKc : 2 * Q ≤ K * V := by
    have : 2 * (θ * C + C₁) ≤ K := by linarith
    rw [hQ]
    have := mul_le_mul_of_nonneg_right this hV
    linarith
  have ha : ‖p‖ ^ α / K ≤ θ / (2 * C) * ‖p‖ ^ α := by
    rw [div_eq_mul_inv, mul_comm, ← one_div]
    exact mul_le_mul_of_nonneg_right hKa hα'
  have hb : M / K ≤ M / (2 * C₁) := by
    rw [div_eq_mul_inv, mul_comm, ← one_div]
    calc 1 / K * M ≤ 1 / (2 * C₁) * M := mul_le_mul_of_nonneg_right hKb hM
      _ = M / (2 * C₁) := by ring
  linarith

end Gradient

end

end Papers.GomesUcer2026
