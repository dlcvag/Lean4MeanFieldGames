/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesPimentelSanchezMorgado2015.Spec.Definitions

/-! # The parameter lemma of the subquadratic paper

Proofs of the two targets of `Challenges.Papers.GomesPimentelSanchezMorgado2015.ParameterLemma`:
Lemma 2.1 of Gomes–Pimentel–Sánchez-Morgado (2015) in the range its printed bound describes, and
the remark after it. The paper proves the lemma with Mathematica. The proof here is by hand, and
is written out in `docs/drafts/2026-11-18-gpsm-lemma-2-1.md`; every lemma below names the step of
that document it formalizes.

Plan of the proof (sections 2 to 4 of the document):
* `two_div_lt_threshold`: the difference is an explicit positive quotient (Identity 2).
* `admissible_of_reduced`: Lemma R, the family `λ = 0` in the two unknowns `ρ`, `σ`. Its
  conditions are checked in `reduced_first`, `reduced_second` and `reduced_third`.
* `admissible_case0`: `α (d - 2) < 2`, with `υ = 0`.
* `admissible_case1a`: `ρ = c α (d - 2) / 2`, `σ = 1 / (d (α + 1))`.
* `admissible_case1b`: one Newton step from `ρ_b` (`exists_rho`), and `σ` from
  `exists_between` (`admissible_of_window`).
* `admissible_of_lt_threshold`: Theorem A, from the three cases.

The targets are restated at the end under the challenge's names.
-/

set_option autoImplicit false
noncomputable section

namespace Papers.GomesPimentelSanchezMorgado2015.ParameterLemma

open SubquadraticMFGParameters

/-! ## The threshold and the remark (section 2) -/

/-- `s = 4 + 2γ - γ²`, which lies in `(4, 5)` for `1 < γ < 2`. -/
private def s (γ : ℝ) : ℝ := 4 + 2 * γ - γ ^ 2

private lemma four_lt_s {γ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) : 4 < s γ := by
  unfold s; nlinarith

/-- `d s - 2γ(4 - γ) > 0`: the factor of the threshold's denominator that depends on `d`. -/
private lemma den_pos {d γ : ℝ} (hd : 2 < d) (hγ₁ : 1 < γ) (hγ₂ : γ < 2) :
    0 < d * s γ - 2 * γ * (4 - γ) := by
  have hs := four_lt_s hγ₁ hγ₂
  nlinarith [sq_nonneg (γ - 2), mul_pos (sub_pos.mpr hd) (sub_pos.mpr hs)]

/-- The denominator of `threshold` is not zero. -/
private lemma threshold_den_ne {d γ : ℝ} (hd : 2 < d) (hγ₁ : 1 < γ) (hγ₂ : γ < 2) :
    (-2 + d) * (-4 + γ) * (-1 + γ) * γ * (-2 * (-4 + γ) * γ + d * (-4 + (-2 + γ) * γ)) ≠ 0 := by
  have h5 : -2 * (-4 + γ) * γ + d * (-4 + (-2 + γ) * γ) ≠ 0 := by
    have h := den_pos hd hγ₁ hγ₂
    have : -2 * (-4 + γ) * γ + d * (-4 + (-2 + γ) * γ) = -(d * s γ - 2 * γ * (4 - γ)) := by
      unfold s; ring
    rw [this]; exact neg_ne_zero.mpr h.ne'
  have h1 : -2 + d ≠ 0 := by linarith
  have h2 : -4 + γ ≠ 0 := by linarith
  have h3 : -1 + γ ≠ 0 := by linarith
  have h4 : γ ≠ 0 := by linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5

/-- The positive denominator of Identity 2. -/
private lemma gap_den_pos {d γ : ℝ} (hd : 2 < d) (hγ₁ : 1 < γ) (hγ₂ : γ < 2) :
    0 < γ * (d - 2) * (4 - γ) * (γ - 1) * (d * s γ - 2 * γ * (4 - γ)) :=
  mul_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith))
    (den_pos hd hγ₁ hγ₂)

/-- Identity 2: `T - 2/(d-2)` as a quotient of positive quantities. -/
private lemma threshold_sub {d γ : ℝ} (hd : 2 < d) (hγ₁ : 1 < γ) (hγ₂ : γ < 2) :
    threshold d γ - 2 / (d - 2) =
      2 * d * (2 - γ) ^ 2 * s γ /
        (γ * (d - 2) * (4 - γ) * (γ - 1) * (d * s γ - 2 * γ * (4 - γ))) := by
  have h1 : d - 2 ≠ 0 := by linarith
  rw [threshold, div_sub_div _ _ (threshold_den_ne hd hγ₁ hγ₂) h1,
    div_eq_div_iff (mul_ne_zero (threshold_den_ne hd hγ₁ hγ₂) h1) (gap_den_pos hd hγ₁ hγ₂).ne']
  unfold s; ring

/-- Theorem B, the remark after Lemma 2.1. -/
theorem two_div_lt_threshold {d γ : ℝ} (hd : 2 < d) (hγ₁ : 1 < γ) (hγ₂ : γ < 2) :
    2 / (d - 2) < threshold d γ := by
  rw [← sub_pos, threshold_sub hd hγ₁ hγ₂]
  have hs : 0 < s γ := by linarith [four_lt_s hγ₁ hγ₂]
  have h2γ : 0 < 2 - γ := by linarith
  have hd0 : 0 < d := by linarith
  exact div_pos (mul_pos (mul_pos (mul_pos two_pos hd0) (pow_pos h2γ 2)) hs)
    (gap_den_pos hd hγ₁ hγ₂)

/-! ## Lemma R: the family `λ = 0` (section 3) -/

/-- Conditions (36), (37) and (38) for the parameters of Lemma R. Here `W = d - 2 + dρ`. -/
private lemma reduced_first {d α c ρ σ W υ θ β₀ : ℝ} (hd0 : 0 < d) (hd2 : 0 < d - 2)
    (hα : 0 < α) (hc0 : 0 < c) (hσ : 0 < σ) (hW : 0 < W) (hWdef : W = d - 2 + d * ρ)
    (hυ0 : 0 < υ) (hυ1 : υ < 1) (hθ0 : 0 < θ) (hβ0 : 0 < β₀)
    (h1υ : 1 - υ = (α + 1) * σ) (hθm : θ * (c * α * d * σ) = 2 - c * α * d * ρ * σ)
    (hυβ : υ = β₀ * θ * (ρ * σ)) (hkeyW : c * α * σ * W < 2)
    (h2a : α * σ * (d * (1 + ρ)) < 2) :
    d / (σ * W) = d * (α + 1) * β₀ * θ / ((α + 1) * d * υ + θ * β₀ * (d - 2) * (1 - υ)) ∧
    1 / σ = (α + 1) / (1 - υ) ∧
    d / 2 < d / (c * α * σ * W) ∧
    1 / (c * α * σ) =
      d / (c * α * σ * W) * (d * (θ - 1) + 2) / (2 * (d / (c * α * σ * W)) - d) ∧
    d / 2 < d / (σ * W) / (1 / σ) * ((1 / σ - α) / α) := by
  have hα1 : 0 < α + 1 := by linarith
  have hασ : 0 < α * σ := mul_pos hα hσ
  have hk : 0 < c * α * σ := mul_pos (mul_pos hc0 hα) hσ
  have hWσ : 0 < σ * W := mul_pos hσ hW
  have hkW : 0 < c * α * σ * W := mul_pos hk hW
  have hσne : σ ≠ 0 := hσ.ne'
  have hαne : α ≠ 0 := hα.ne'
  have hcne : c ≠ 0 := hc0.ne'
  have hdne : d ≠ 0 := hd0.ne'
  have hWne : W ≠ 0 := hW.ne'
  have h37a : d / 2 < d / (c * α * σ * W) := by
    rw [div_lt_div_iff₀ two_pos hkW]; nlinarith [mul_lt_mul_of_pos_left hkeyW hd0]
  refine ⟨?_, ?_, h37a, ?_, ?_⟩
  · -- (36), `b`
    have hden : 0 < (α + 1) * d * υ + θ * β₀ * (d - 2) * (1 - υ) := by
      have h1 : 0 < (α + 1) * d * υ := mul_pos (mul_pos hα1 hd0) hυ0
      have h2 : 0 < θ * β₀ * (d - 2) * (1 - υ) :=
        mul_pos (mul_pos (mul_pos hθ0 hβ0) hd2) (by linarith)
      linarith
    rw [div_eq_div_iff hWσ.ne' hden.ne', hWdef]
    linear_combination (d ^ 2 * (α + 1)) * hυβ + (d * θ * β₀ * (d - 2)) * h1υ
  · -- (36), `a`
    rw [h1υ, div_mul_eq_div_div, div_self hα1.ne']
  · -- (37), the formula for `r`
    have h2pd : 2 * (d / (c * α * σ * W)) - d ≠ 0 := by
      have : 0 < 2 * (d / (c * α * σ * W)) - d := by linarith
      exact this.ne'
    have hkey2 : 2 - c * α * σ * W ≠ 0 := by linarith
    have hθ' : d * (θ - 1) + 2 = (2 - c * α * σ * W) / (c * α * σ) := by
      rw [eq_div_iff hk.ne', hWdef]; linear_combination hθm
    have hp' : 2 * (d / (c * α * σ * W)) - d = d * (2 - c * α * σ * W) / (c * α * σ * W) := by
      field_simp
    rw [hθ', hp']; field_simp
  · -- (38)
    have e : d / (σ * W) / (1 / σ) * ((1 / σ - α) / α) = d * (1 - α * σ) / (W * (α * σ)) := by
      field_simp
    rw [e, div_lt_div_iff₀ two_pos (mul_pos hW hασ)]
    have e2 : α * σ * (d * (1 + ρ)) = α * σ * W + 2 * (α * σ) := by rw [hWdef]; ring
    nlinarith [h2a, mul_pos hd0 hασ]

/-- Conditions (39), (40) and (41) for the parameters of Lemma R. -/
private lemma reduced_second {d α ζ ρ σ W : ℝ} (hd0 : 0 < d) (hd2 : 0 < d - 2)
    (hα : 0 < α) (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (hσ : 0 < σ) (hW : 0 < W)
    (hWdef : W = d - 2 + d * ρ)
    (h5 : (1 - ζ) * (α * d) + ζ * (α * σ * (d * (1 + ρ))) * (α + 1) < 2 * (α + 1)) :
    ∃ p' r' : ℝ, d / 2 < p' * ((r' - 1) / r') ∧
      1 / p' = (1 - ζ) / ((1 + 1 / α) * (d / (d - 2))) + ζ / (d / (σ * W) / α) ∧
      1 / r' = (1 - ζ) / (1 + 1 / α) + ζ / (1 / σ / α) := by
  have hα1 : 0 < α + 1 := by linarith
  have hσne : σ ≠ 0 := hσ.ne'
  have hαne : α ≠ 0 := hα.ne'
  have hdne : d ≠ 0 := hd0.ne'
  have hWne : W ≠ 0 := hW.ne'
  have hα1ne : α + 1 ≠ 0 := hα1.ne'
  have hd2ne : d - 2 ≠ 0 := hd2.ne'
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ,
      X = (1 - ζ) * α * (d - 2) / ((α + 1) * d) + ζ * α * σ * W / d := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = (1 - ζ) * α / (α + 1) + ζ * α * σ := ⟨_, rfl⟩
  have h1ζ : 0 ≤ 1 - ζ := by linarith
  have hX0 : 0 < X := by
    rw [hXdef]
    have h1 : 0 ≤ (1 - ζ) * α * (d - 2) / ((α + 1) * d) :=
      div_nonneg (mul_nonneg (mul_nonneg h1ζ hα.le) hd2.le) (mul_pos hα1 hd0).le
    have h2 : 0 < ζ * α * σ * W / d :=
      div_pos (mul_pos (mul_pos (mul_pos hζ₀ hα) hσ) hW) hd0
    linarith
  have hY0 : 0 < Y := by
    rw [hYdef]
    have h1 : 0 ≤ (1 - ζ) * α / (α + 1) := div_nonneg (mul_nonneg h1ζ hα.le) hα1.le
    have h2 : 0 < ζ * α * σ := mul_pos (mul_pos hζ₀ hα) hσ
    linarith
  have hXY : d * X + 2 * Y < 2 := by
    have hsum : (d * X + 2 * Y) * (α + 1)
        = (1 - ζ) * (α * d) + ζ * (α * σ * (d * (1 + ρ))) * (α + 1) := by
      rw [hXdef, hYdef, hWdef]; field_simp; ring
    have : (d * X + 2 * Y) * (α + 1) < 2 * (α + 1) := by rw [hsum]; exact h5
    exact lt_of_mul_lt_mul_right this hα1.le
  refine ⟨1 / X, 1 / Y, ?_, ?_, ?_⟩
  · have e : 1 / X * ((1 / Y - 1) / (1 / Y)) = (1 - Y) / X := by
      have := hX0.ne'; have := hY0.ne'; field_simp
    rw [e, div_lt_div_iff₀ two_pos hX0]; linarith
  · rw [one_div_one_div, hXdef]; field_simp
  · rw [one_div_one_div, hYdef]; field_simp

/-- Conditions (42), (43), (45), (46), (49) and (50) for the parameters of Lemma R. -/
private lemma reduced_third {d γ α c ζ ρ σ W υ θ β₀ : ℝ} (hd0 : 0 < d) (hγ₁ : 1 < γ)
    (hγ₂ : γ < 2) (hα : 0 < α) (hc0 : 0 < c) (hceq : c = 2 * (γ - 1) / γ) (hρ : 0 < ρ)
    (hσ : 0 < σ) (hW : 0 < W) (hθ1 : 1 < θ) (hβ0 : 0 < β₀)
    (hυβ : υ = β₀ * θ * (ρ * σ))
    (h1a : (2 + γ * ζ) * ρ < 2) (h1b : γ * (4 - γ) * ζ * ρ < 2 * (2 - γ)) :
    1 / (2 * (γ - 1) * (1 / (c * α * σ))) = 0 / γ + (1 - 0) / (γ / (α * σ)) ∧
    1 / (2 * (γ - 1) * (d / (c * α * σ * W))) = 0 / γ + (1 - 0) / (γ * d / (α * σ * W)) ∧
    γ / (α * σ) / γ = 1 / σ / α ∧
    γ * d / (α * σ * W) / γ = d / (σ * W) / α ∧
    (1 - 0) * (γ - 1) * (4 * ζ - γ * ζ) / (2 - γ)
      * (1 / (c * α * σ) * υ * α * (1 - 1 / θ) / (β₀ * (θ - 1))) < 1 ∧
    (1 - 0) * (γ - 1) * (2 + γ * ζ) / γ
      * (1 / (c * α * σ) * υ * α * (1 - 1 / θ) / (β₀ * (θ - 1))) < 1 := by
  have hγ : 0 < γ := by linarith
  have h2γ : 0 < 2 - γ := by linarith
  have hσne : σ ≠ 0 := hσ.ne'
  have hαne : α ≠ 0 := hα.ne'
  have hcne : c ≠ 0 := hc0.ne'
  have hdne : d ≠ 0 := hd0.ne'
  have hWne : W ≠ 0 := hW.ne'
  have hγne : γ ≠ 0 := hγ.ne'
  have hρne : ρ ≠ 0 := hρ.ne'
  have hθne : θ ≠ 0 := by linarith
  have hβne : β₀ ≠ 0 := hβ0.ne'
  have hγ1ne : γ - 1 ≠ 0 := by linarith
  have h2γne : 2 - γ ≠ 0 := h2γ.ne'
  have hθ1ne : θ - 1 ≠ 0 := by linarith
  -- the common factor of (49) and (50) is `ρ/c`
  have hK : 1 / (c * α * σ) * υ * α * (1 - 1 / θ) / (β₀ * (θ - 1)) = ρ / c := by
    rw [hυβ]; field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hceq]; field_simp; ring
  · rw [hceq]; field_simp; ring
  · field_simp
  · field_simp
  · rw [hK, hceq]
    have e : (1 - 0) * (γ - 1) * (4 * ζ - γ * ζ) / (2 - γ) * (ρ / (2 * (γ - 1) / γ))
        = γ * (4 - γ) * ζ * ρ / (2 * (2 - γ)) := by
      field_simp; ring
    rw [e, div_lt_one (mul_pos two_pos h2γ)]; exact h1b
  · rw [hK, hceq]
    have e : (1 - 0) * (γ - 1) * (2 + γ * ζ) / γ * (ρ / (2 * (γ - 1) / γ))
        = (2 + γ * ζ) * ρ / 2 := by field_simp; ring
    rw [e, div_lt_one two_pos]; exact h1a

/-- Lemma R. Here `c = 2(γ-1)/γ`, given by `hc`. Hypotheses `h3`, `h4` are (R3), (R4) before
dividing: they say `(d-2) υ < d θ ρ σ` and `θ ρ σ ≤ υ`, times `c α`. `h5` is (R5) times
`2 (α + 1)`. -/
theorem admissible_of_reduced {d γ α c ζ ρ σ : ℝ} (hd : 2 < d) (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hα : 0 < α) (hc : c * γ = 2 * (γ - 1)) (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (hρ : 0 < ρ)
    (hσ : 0 < σ)
    (h1a : (2 + γ * ζ) * ρ < 2) (h1b : γ * (4 - γ) * ζ * ρ < 2 * (2 - γ))
    (h2a : α * σ * (d * (1 + ρ)) < 2) (h2b : (α + 1) * σ < 1)
    (h3 : (d - 2) * (1 - (α + 1) * σ) * (c * α) < ρ * (2 - c * α * d * ρ * σ))
    (h4 : ρ * (2 - c * α * d * ρ * σ) ≤ d * (1 - (α + 1) * σ) * (c * α))
    (h5 : (1 - ζ) * (α * d) + ζ * (α * σ * (d * (1 + ρ))) * (α + 1) < 2 * (α + 1)) :
    Admissible d γ α := by
  have hγ : 0 < γ := by linarith
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d - 2 := by linarith
  have hα1 : 0 < α + 1 := by linarith
  have hc0 : 0 < c := by
    have : 0 < c * γ := by rw [hc]; linarith
    exact (mul_pos_iff_of_pos_right hγ).mp this
  have hc1 : c < 1 := by
    have : c * γ < 1 * γ := by rw [hc]; linarith
    exact lt_of_mul_lt_mul_right this hγ.le
  have hceq : c = 2 * (γ - 1) / γ := by rw [eq_div_iff hγ.ne']; exact hc
  -- `W = d - 2 + dρ`, so that `1/b = σ W / d`
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = d - 2 + d * ρ := ⟨_, rfl⟩
  have hW : 0 < W := by rw [hWdef]; nlinarith [mul_pos hd0 hρ]
  have hασ : 0 < α * σ := mul_pos hα hσ
  have hk : 0 < c * α * σ := mul_pos (mul_pos hc0 hα) hσ
  -- `c α σ d (1+ρ) < 2`, from (38) and `c < 1`
  have hkey : c * (α * σ * (d * (1 + ρ))) < 2 := by
    have hpos : 0 < α * σ * (d * (1 + ρ)) := mul_pos hασ (mul_pos hd0 (by linarith))
    nlinarith [mul_lt_mul_of_pos_right hc1 hpos]
  have hkeyW : c * α * σ * W < 2 := by
    have : c * α * σ * W = c * (α * σ * (d * (1 + ρ))) - 2 * (c * α * σ) := by
      rw [hWdef]; ring
    linarith
  have hθnum : 0 < 2 - c * α * d * ρ * σ := by
    have : c * (α * σ * (d * (1 + ρ))) - c * α * d * ρ * σ = c * α * σ * d := by ring
    nlinarith [mul_pos hk hd0]
  -- the free parameters
  obtain ⟨υ, hυdef⟩ : ∃ υ : ℝ, υ = 1 - (α + 1) * σ := ⟨_, rfl⟩
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = (2 - c * α * d * ρ * σ) / (c * α * d * σ) := ⟨_, rfl⟩
  obtain ⟨β₀, hβdef⟩ : ∃ β₀ : ℝ, β₀ = υ / (θ * ρ * σ) := ⟨_, rfl⟩
  have hcαdσ : 0 < c * α * d * σ := mul_pos (mul_pos (mul_pos hc0 hα) hd0) hσ
  have h1υ : 1 - υ = (α + 1) * σ := by rw [hυdef]; ring
  have hυ0 : 0 < υ := by rw [hυdef]; linarith
  have hυ1 : υ < 1 := by nlinarith [mul_pos hα1 hσ]
  have hθ0 : 0 < θ := by rw [hθdef]; exact div_pos hθnum hcαdσ
  have hθm : θ * (c * α * d * σ) = 2 - c * α * d * ρ * σ := by
    rw [hθdef]; exact div_mul_cancel₀ _ hcαdσ.ne'
  have hθ1 : 1 < θ := by
    rw [hθdef, lt_div_iff₀ hcαdσ]
    have : c * (α * σ * (d * (1 + ρ))) = c * α * d * σ + c * α * d * ρ * σ := by ring
    linarith
  have hθρσ0 : 0 < θ * ρ * σ := mul_pos (mul_pos hθ0 hρ) hσ
  have hβm : β₀ * (θ * ρ * σ) = υ := by rw [hβdef]; exact div_mul_cancel₀ _ hθρσ0.ne'
  have hβ0 : 0 < β₀ := by rw [hβdef]; exact div_pos hυ0 hθρσ0
  -- `θ ρ σ`, cleared of `θ`: `(θρσ) (cαd) = ρ (2 - cαdρσ)`
  have hθρσ : θ * ρ * σ * (c * α * d) = ρ * (2 - c * α * d * ρ * σ) := by
    have : θ * ρ * σ * (c * α * d) = ρ * (θ * (c * α * d * σ)) := by ring
    rw [this, hθm]
  have hcαd : 0 < c * α * d := mul_pos (mul_pos hc0 hα) hd0
  -- `1 ≤ β₀`, which is (R4)
  have hβ1 : 1 ≤ β₀ := by
    rw [hβdef, le_div_iff₀ hθρσ0, one_mul]
    have : θ * ρ * σ * (c * α * d) ≤ υ * (c * α * d) := by
      rw [hθρσ, hυdef]; nlinarith [h4]
    exact le_of_mul_le_mul_right this hcαd
  -- `β₀ < d/(d-2)`, which is (R3)
  have hβ2 : β₀ < d / (d - 2) := by
    rw [hβdef, div_lt_div_iff₀ hθρσ0 hd2]
    have : υ * (d - 2) * (c * α * d) < d * (θ * ρ * σ) * (c * α * d) := by
      have e : d * (θ * ρ * σ) * (c * α * d) = d * (θ * ρ * σ * (c * α * d)) := by ring
      rw [e, hθρσ, hυdef]; nlinarith [h3, mul_pos hd0 hd0]
    exact lt_of_mul_lt_mul_right this hcαd.le
  have hυβ : υ = β₀ * θ * (ρ * σ) := by rw [← hβm]; ring
  obtain ⟨hb, ha, h37a, h37b, h38⟩ :=
    reduced_first hd0 hd2 hα hc0 hσ hW hWdef hυ0 hυ1 hθ0 hβ0 h1υ hθm hυβ hkeyW h2a
  obtain ⟨p', r', h39, h40, h41⟩ := reduced_second hd0 hd2 hα hζ₀ hζ₁ hσ hW hWdef h5
  obtain ⟨h42, h43, h45, h46, h49, h50⟩ :=
    reduced_third (W := W) hd0 hγ₁ hγ₂ hα hc0 hceq hρ hσ hW hθ1 hβ0 hυβ h1a h1b
  exact ⟨β₀, 0, ζ, υ, θ, 1 / σ, d / (σ * W), 1 / (c * α * σ), r', d / (c * α * σ * W), p',
    γ / (α * σ), γ * d / (α * σ * W), hβ1, hβ2, hυ0.le, hυ1, hθ1, hb, ha, h37a, h37b, h38,
    hζ₀.le, hζ₁, h39, h40, h41, le_rfl, zero_le_one, h42, h43, h45, h46, h49, h50⟩

/-! ## Case 0: `α (d - 2) < 2` (section 4) -/

/-- Case 0: `λ = 0`, `ζ = 0`, `υ = 0`, `β₀ = 1`, `θ = 2 (α + 1) / (c α d)`. -/
theorem admissible_case0 {d γ α : ℝ} (hd : 2 < d) (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hα : 0 < α)
    (h : α * (d - 2) < 2) : Admissible d γ α := by
  have hγ : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d - 2 := by linarith
  have hα1 : 0 < α + 1 := by linarith
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 2 * (γ - 1) / γ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; exact div_pos (mul_pos two_pos hγ1) hγ
  have hc1 : c < 1 := by rw [hcdef, div_lt_one hγ]; linarith
  have hαne : α ≠ 0 := hα.ne'
  have hcne : c ≠ 0 := hc0.ne'
  have hdne : d ≠ 0 := hd0.ne'
  have hγne : γ ≠ 0 := hγ.ne'
  have hα1ne : α + 1 ≠ 0 := hα1.ne'
  have hd2ne : d - 2 ≠ 0 := hd2.ne'
  have hγ1ne : γ - 1 ≠ 0 := hγ1.ne'
  have hcαd : 0 < c * α * d := mul_pos (mul_pos hc0 hα) hd0
  -- `c α d < 2 (α + 1)`, since `c α (d - 2) < α (d - 2) < 2` and `2 c α < 2 α`
  have hcα2 : c * α * (d - 2) < 2 * (α + 1) := by
    nlinarith [mul_lt_mul_of_pos_right hc1 (mul_pos hα hd2)]
  have hθ : c * α * d < 2 * (α + 1) := by
    nlinarith [mul_pos hα hd2, mul_lt_mul_of_pos_right hc1 (mul_pos hα hd0)]
  have hαd : α * d < 2 * (α + 1) := by nlinarith
  have hcα2ne : 2 * (α + 1) - c * α * (d - 2) ≠ 0 := by
    have : 0 < 2 * (α + 1) - c * α * (d - 2) := by linarith
    exact this.ne'
  -- (37), `p > d/2`
  have hp : d / 2 < d * (α + 1) / (c * α * (d - 2)) := by
    rw [div_lt_div_iff₀ two_pos (mul_pos (mul_pos hc0 hα) hd2)]
    nlinarith [mul_lt_mul_of_pos_left hcα2 hd0]
  have h2pd : 2 * (d * (α + 1) / (c * α * (d - 2))) - d ≠ 0 := by
    have : 0 < 2 * (d * (α + 1) / (c * α * (d - 2))) - d := by linarith
    exact this.ne'
  refine ⟨1, 0, 0, 0, 2 * (α + 1) / (c * α * d), α + 1, d * (α + 1) / (d - 2),
    (α + 1) / (c * α), (α + 1) / α, d * (α + 1) / (c * α * (d - 2)),
    (α + 1) * d / (α * (d - 2)), γ * (α + 1) / α, γ * d * (α + 1) / (α * (d - 2)),
    le_rfl, ?_, le_rfl, zero_lt_one, ?_, ?_, ?_, hp, ?_, ?_, le_rfl, zero_le_one, ?_, ?_, ?_,
    le_rfl, zero_le_one, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hd2]; linarith
  · rw [lt_div_iff₀ hcαd]; linarith
  · field_simp; ring
  · simp
  · -- the formula for `r`
    have hp' : 2 * (d * (α + 1) / (c * α * (d - 2))) - d
        = d * (2 * (α + 1) - c * α * (d - 2)) / (c * α * (d - 2)) := by field_simp
    have hθ' : d * (2 * (α + 1) / (c * α * d) - 1) + 2
        = (2 * (α + 1) - c * α * (d - 2)) / (c * α) := by field_simp; ring
    have h9 : (α + 1) * 2 - α * c * (d - 2) ≠ 0 := by
      intro h0; apply hcα2ne; linarith
    rw [hp', hθ']; field_simp
  · -- (38): `α d < 2 (α + 1)`
    have e : d * (α + 1) / (d - 2) / (α + 1) * ((α + 1 - α) / α) = d / ((d - 2) * α) := by
      field_simp; ring
    rw [e, div_lt_div_iff₀ two_pos (mul_pos hd2 hα)]; nlinarith [mul_pos hd0 hα]
  · -- (39) with `ζ = 0`
    have e : (α + 1) * d / (α * (d - 2)) * (((α + 1) / α - 1) / ((α + 1) / α))
        = d / (α * (d - 2)) := by field_simp; ring
    rw [e, div_lt_div_iff₀ two_pos (mul_pos hα hd2)]; nlinarith [mul_pos hd0 hα]
  · field_simp; ring
  · field_simp; ring
  · rw [hcdef]; field_simp; ring
  · rw [hcdef]; field_simp; ring
  · field_simp
  · field_simp
  · simp
  · simp

/-! ## Cases 1a and 1b: `α (d - 2) ≥ 2` (section 4) -/

/-- `ρ_b = 2(2-γ)/(γ(4-γ))`, the largest ratio allowed by (49) when `ζ = 1`. -/
private def rhoB (γ : ℝ) : ℝ := 2 * (2 - γ) / (γ * (4 - γ))

private lemma rhoB_pos {γ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) : 0 < rhoB γ :=
  div_pos (mul_pos two_pos (by linarith)) (mul_pos (by linarith) (by linarith))

private lemma rhoB_lt {γ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) : rhoB γ < 2 / 3 := by
  have hpos : 0 < γ * (4 - γ) := mul_pos (by linarith) (by linarith)
  rw [rhoB, div_lt_div_iff₀ hpos (by norm_num)]
  nlinarith

/-- For `ζ = 1`, a ratio below `ρ_b` satisfies both parts of (R1). -/
private lemma r1_of_lt_rhoB {γ ρ : ℝ} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (h : ρ < rhoB γ) : (2 + γ * 1) * ρ < 2 ∧ γ * (4 - γ) * 1 * ρ < 2 * (2 - γ) := by
  have hpos : 0 < γ * (4 - γ) := mul_pos (by linarith) (by linarith)
  have hb : ρ * (γ * (4 - γ)) < 2 * (2 - γ) := by
    rw [rhoB, lt_div_iff₀ hpos] at h; exact h
  refine ⟨?_, by linarith⟩
  -- `(2+γ) ρ γ (4-γ) < 2 (2-γ)(2+γ) < 2 γ (4-γ)`
  have h2 : (2 + γ * 1) * ρ * (γ * (4 - γ)) < 2 * (γ * (4 - γ)) := by
    nlinarith [mul_lt_mul_of_pos_left hb (by linarith : (0:ℝ) < 2 + γ)]
  exact lt_of_mul_lt_mul_right h2 hpos.le

/-- Case 1a: `ρ = c α (d - 2) / 2 < ρ_b`. It does not use `α < threshold d γ`. -/
theorem admissible_case1a {d γ α : ℝ} (hd : 2 < d) (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hα : 0 < α)
    (h : 2 ≤ α * (d - 2)) (hρ : 2 * (γ - 1) / γ * α * (d - 2) / 2 < rhoB γ) :
    Admissible d γ α := by
  have hγ : 0 < γ := by linarith
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d - 2 := by linarith
  have hα1 : 0 < α + 1 := by linarith
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 2 * (γ - 1) / γ := ⟨_, rfl⟩
  rw [← hcdef] at hρ
  have hc0 : 0 < c := by rw [hcdef]; exact div_pos (mul_pos two_pos (by linarith)) hγ
  have hcγ : c * γ = 2 * (γ - 1) := by rw [hcdef]; exact div_mul_cancel₀ _ hγ.ne'
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = c * α * (d - 2) / 2 := ⟨_, rfl⟩
  rw [← hρdef] at hρ
  have hρ0 : 0 < ρ := by rw [hρdef]; exact div_pos (mul_pos (mul_pos hc0 hα) hd2) two_pos
  have hρ1 : ρ < 1 := by linarith [rhoB_lt hγ₁ hγ₂]
  have hρsq : ρ ^ 2 < 1 := by nlinarith
  obtain ⟨h1a, h1b⟩ := r1_of_lt_rhoB hγ₁ hγ₂ hρ
  -- `c α (d - 2) = 2ρ`
  have hcα : c * α * (d - 2) = 2 * ρ := by rw [hρdef]; ring
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = 1 / (d * (α + 1)) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσdef]; exact div_pos one_pos (mul_pos hd0 hα1)
  -- `σ d (α + 1) = 1`
  have hσm : σ * (d * (α + 1)) = 1 := by
    rw [hσdef]; exact div_mul_cancel₀ _ (mul_pos hd0 hα1).ne'
  have hασ : (α + 1) * σ * d = 1 := by linarith
  have h2a : α * σ * (d * (1 + ρ)) < 2 := by
    have e : α * σ * (d * (1 + ρ)) * (α + 1) = α * (1 + ρ) * (σ * (d * (α + 1))) := by ring
    have : α * σ * (d * (1 + ρ)) * (α + 1) < 2 * (α + 1) := by
      rw [e, hσm]; nlinarith [mul_pos hα hρ0]
    exact lt_of_mul_lt_mul_right this hα1.le
  have h2b : (α + 1) * σ < 1 := by
    have : (α + 1) * σ * d < 1 * d := by rw [hασ]; linarith
    exact lt_of_mul_lt_mul_right this hd0.le
  refine admissible_of_reduced (c := c) (ζ := 1) (ρ := ρ) (σ := σ) hd hγ₁ hγ₂ hα hcγ
    zero_lt_one le_rfl hρ0 hσ0 h1a h1b h2a h2b ?_ ?_ ?_
  · -- (R3): with `k = d - 2` the claim is `0 < 2ρ σ ((d-2)(α+1) - dρ²)`, times `d - 2`
    have hD : 0 < (d - 2) * (α + 1) - d * ρ ^ 2 := by nlinarith
    have key : (ρ * (2 - c * α * d * ρ * σ)
        - (d - 2) * (1 - (α + 1) * σ) * (c * α)) * (d - 2)
        = 2 * ρ * σ * ((d - 2) * (α + 1) - d * ρ ^ 2) := by
      linear_combination (-(ρ ^ 2 * d * σ) - (d - 2) * (1 - (α + 1) * σ)) * hcα
    have : 0 < 2 * ρ * σ * ((d - 2) * (α + 1) - d * ρ ^ 2) :=
      mul_pos (mul_pos (mul_pos two_pos hρ0) hσ0) hD
    nlinarith
  · -- (R4): `θ ρ σ ≤ υ`, with slack
    have key : (d * (1 - (α + 1) * σ) * (c * α)
        - ρ * (2 - c * α * d * ρ * σ)) * (d - 2)
        = 2 * ρ * (d * (1 - (α + 1) * σ) - (d - 2) + d * ρ ^ 2 * σ) := by
      linear_combination (d * (1 - (α + 1) * σ) + ρ ^ 2 * d * σ) * hcα
    have h1 : d * (1 - (α + 1) * σ) - (d - 2) + d * ρ ^ 2 * σ = 1 + d * ρ ^ 2 * σ := by
      linarith
    have h2 : 0 ≤ d * ρ ^ 2 * σ := mul_nonneg (mul_nonneg hd0.le (sq_nonneg ρ)) hσ0.le
    have h3 : 0 ≤ 2 * ρ * (d * (1 - (α + 1) * σ) - (d - 2) + d * ρ ^ 2 * σ) := by
      rw [h1]; exact mul_nonneg (mul_nonneg zero_le_two hρ0.le) (by linarith)
    nlinarith
  · -- (R5) with `ζ = 1` is (38) again
    nlinarith [mul_lt_mul_of_pos_right h2a hα1]

/-- The quadratic of section 3, multiplied by `c`: the window in `σ` is not empty exactly when
`qc d c α ρ > 0`. -/
private def qc (d c α ρ : ℝ) : ℝ :=
  2 * d * (1 - c) * ρ ^ 2 + d * (2 - c * α * (d - 2)) * ρ - c * (d - 2) * (α * (d - 2) - 2)

/-- Fact 2 at `ρ = ρ_b`: `α < T` gives `qc ρ_b > 0`. -/
private lemma qc_rhoB_pos {d γ α c : ℝ} (hd : 2 < d) (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hceq : c = 2 * (γ - 1) / γ) (h : α < threshold d γ) : 0 < qc d c α (rhoB γ) := by
  have hγ : 0 < γ := by linarith
  have h4γ : 0 < 4 - γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  have hd2 : 0 < d - 2 := by linarith
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = d * s γ - 2 * γ * (4 - γ) := ⟨_, rfl⟩
  have hB : 0 < B := by rw [hBdef]; exact den_pos hd hγ₁ hγ₂
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = threshold d γ := ⟨_, rfl⟩
  have hT : T = 2 / (d - 2) +
      2 * d * (2 - γ) ^ 2 * s γ / (γ * (d - 2) * (4 - γ) * (γ - 1) * B) := by
    have := threshold_sub hd hγ₁ hγ₂
    rw [← hTdef, ← hBdef] at this; linarith
  rw [← hTdef] at h
  -- `qc ρ_b = c (d-2) B / (γ (4-γ)) (T - α)`
  have key : qc d c α (rhoB γ) = c * (d - 2) * B / (γ * (4 - γ)) * (T - α) := by
    have hγne : γ ≠ 0 := hγ.ne'
    have h4γne : 4 - γ ≠ 0 := h4γ.ne'
    have hγ1ne : γ - 1 ≠ 0 := hγ1.ne'
    have hd2ne : d - 2 ≠ 0 := hd2.ne'
    have hBne : B ≠ 0 := hB.ne'
    rw [hT, qc, rhoB, hceq]
    field_simp
    rw [hBdef, s]
    ring
  rw [key]
  have hc0 : 0 < c := by rw [hceq]; exact div_pos (mul_pos two_pos hγ1) hγ
  exact mul_pos (div_pos (mul_pos (mul_pos hc0 hd2) hB) (mul_pos hγ h4γ)) (by linarith)

/-- Fact 3: where the window is not empty, `c α d ρ < 2 (α + 1)`. -/
private lemma fact_three {d α c ρ : ℝ} (hd : 2 < d) (hα : 0 < α) (hc0 : 0 < c) (hc1 : c < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hq : 0 < qc d c α ρ) : c * α * d * ρ < 2 * (α + 1) := by
  have hd2 : 0 < d - 2 := by linarith
  by_cases hsmall : c * d * ρ ≤ 2
  · nlinarith [mul_le_mul_of_nonneg_left hsmall hα.le]
  · push Not at hsmall
    -- `M = (d-2)(d(1+ρ)-2)` and `N` with `qc = N - α c M`
    have hM : 0 < (d - 2) * (d * (1 + ρ) - 2) := mul_pos hd2 (by nlinarith)
    have hcM : 0 < c * ((d - 2) * (d * (1 + ρ) - 2)) := mul_pos hc0 hM
    have hN : α * (c * ((d - 2) * (d * (1 + ρ) - 2)))
        < 2 * c * (d - 2) - 2 * c * d * ρ ^ 2 + 2 * d * ρ * (1 + ρ) := by
      unfold qc at hq; nlinarith
    -- the identity behind Fact 3, with a positive right side
    have hid : 2 * (c * ((d - 2) * (d * (1 + ρ) - 2)))
        - (c * d * ρ - 2) * (2 * c * (d - 2) - 2 * c * d * ρ ^ 2 + 2 * d * ρ * (1 + ρ))
        = 2 * d * (c * (d - 2) * (1 - ρ ^ 2) * (1 + ρ * (1 - c))
            + 2 * ρ * (c * (1 - ρ) + (1 - c) * (1 + ρ - c * ρ ^ 2))) := by ring
    have h1ρ : 0 < 1 - ρ := by linarith
    have h1c : 0 < 1 - c := by linarith
    have hρsq : 0 < 1 - ρ ^ 2 := by nlinarith
    have hpos : 0 < 2 * d * (c * (d - 2) * (1 - ρ ^ 2) * (1 + ρ * (1 - c))
        + 2 * ρ * (c * (1 - ρ) + (1 - c) * (1 + ρ - c * ρ ^ 2))) := by
      have t1 : 0 < c * (d - 2) * (1 - ρ ^ 2) * (1 + ρ * (1 - c)) :=
        mul_pos (mul_pos (mul_pos hc0 hd2) hρsq) (by nlinarith [mul_pos hρ0 h1c])
      have t2 : 0 < 1 + ρ - c * ρ ^ 2 := by nlinarith [mul_pos hc0 hρ0, mul_pos hρ0 h1ρ]
      have t3 : 0 < 2 * ρ * (c * (1 - ρ) + (1 - c) * (1 + ρ - c * ρ ^ 2)) :=
        mul_pos (mul_pos two_pos hρ0) (by nlinarith [mul_pos hc0 h1ρ, mul_pos h1c t2])
      exact mul_pos (mul_pos two_pos (by linarith)) (by linarith)
    have hcd : 0 < c * d * ρ - 2 := by linarith
    -- `α (cdρ - 2) (cM) < (cdρ - 2) N < 2 cM`
    have h1 : α * (c * d * ρ - 2) * (c * ((d - 2) * (d * (1 + ρ) - 2)))
        < 2 * (c * ((d - 2) * (d * (1 + ρ) - 2))) := by
      nlinarith [mul_lt_mul_of_pos_left hN hcd]
    have h2 := lt_of_mul_lt_mul_right h1 hcM.le
    nlinarith

/-- One Newton step from `ρ_b`: a ratio `0 < ρ < ρ_b` at which the window is still open. -/
private lemma exists_rho {d γ α c : ℝ} (hd : 2 < d) (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (h : 2 ≤ α * (d - 2)) (hc0 : 0 < c) (hc1 : c < 1) (hqb : 0 < qc d c α (rhoB γ)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < rhoB γ ∧ 0 < qc d c α ρ := by
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d - 2 := by linarith
  obtain ⟨ρb, hρbdef⟩ : ∃ ρb : ℝ, ρb = rhoB γ := ⟨_, rfl⟩
  have hρb0 : 0 < ρb := by rw [hρbdef]; exact rhoB_pos hγ₁ hγ₂
  rw [← hρbdef] at hqb ⊢
  -- one Newton step from `ρ_b`: `m` is the derivative of `qc` at `ρ_b`
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = 4 * d * (1 - c) * ρb + d * (2 - c * α * (d - 2)) := ⟨_, rfl⟩
  have hc1' : 0 < 1 - c := by linarith
  have hq0 : 0 ≤ c * (d - 2) * (α * (d - 2) - 2) :=
    mul_nonneg (mul_pos hc0 hd2).le (by linarith)
  -- tangent at `ρ_b`, evaluated at `0`: `qc ρ_b ≤ m ρ_b`
  have htan : qc d c α ρb ≤ m * ρb := by
    have : m * ρb - qc d c α ρb
        = 2 * d * (1 - c) * ρb ^ 2 + c * (d - 2) * (α * (d - 2) - 2) := by
      rw [hmdef, qc]; ring
    have h2 : 0 ≤ 2 * d * (1 - c) * ρb ^ 2 :=
      mul_nonneg (mul_nonneg (mul_pos two_pos hd0).le hc1'.le) (sq_nonneg ρb)
    linarith
  have hm : 0 < m := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg hρb0.le]
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = qc d c α ρb / (2 * m) := ⟨_, rfl⟩
  have hδm : δ * (2 * m) = qc d c α ρb := by
    rw [hδdef]; exact div_mul_cancel₀ _ (mul_pos two_pos hm).ne'
  have hδ0 : 0 < δ := by rw [hδdef]; exact div_pos hqb (mul_pos two_pos hm)
  have hδle : δ ≤ ρb / 2 := by
    have : δ * (2 * m) ≤ ρb / 2 * (2 * m) := by rw [hδm]; linarith
    exact le_of_mul_le_mul_right this (mul_pos two_pos hm)
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = ρb - δ := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρdef]; linarith
  have hρlt : ρ < ρb := by rw [hρdef]; linarith
  -- `qc ρ = qc ρ_b - m δ + 2d(1-c) δ² ≥ qc ρ_b / 2`
  have hq : 0 < qc d c α ρ := by
    have e : qc d c α ρ = qc d c α ρb - m * δ + 2 * d * (1 - c) * δ ^ 2 := by
      rw [hρdef, hmdef, qc, qc]; ring
    have h2 : 0 ≤ 2 * d * (1 - c) * δ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_pos two_pos hd0).le hc1'.le) (sq_nonneg δ)
    have h3 : m * δ = qc d c α ρb / 2 := by linarith
    rw [e, h3]; linarith
  exact ⟨ρ, hρ0, hρlt, hq⟩

/-- The window in `σ`: for `0 < ρ < ρ_b` with `2ρ < c α (d - 2)` and `qc ρ > 0`, Lemma R
applies with `ζ = 1`. -/
private lemma admissible_of_window {d γ α c ρ : ℝ} (hd : 2 < d) (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hα : 0 < α) (h : 2 ≤ α * (d - 2)) (hc0 : 0 < c) (hc1 : c < 1)
    (hcγ : c * γ = 2 * (γ - 1)) (hρ0 : 0 < ρ) (hρlt : ρ < rhoB γ)
    (hk : 2 * ρ < c * α * (d - 2)) (hq : 0 < qc d c α ρ) : Admissible d γ α := by
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d - 2 := by linarith
  have hα1 : 0 < α + 1 := by linarith
  have hcα : 0 < c * α := mul_pos hc0 hα
  have hρ1 : ρ < 1 := by linarith [rhoB_lt hγ₁ hγ₂]
  obtain ⟨h1a, h1b⟩ := r1_of_lt_rhoB hγ₁ hγ₂ hρlt
  have hf3 := fact_three hd hα hc0 hc1 hρ0 hρ1 hq
  -- the window in `σ`
  have hρsq : ρ ^ 2 < 1 := by nlinarith
  have hD3 : 0 < (d - 2) * (α + 1) - d * ρ ^ 2 := by nlinarith
  have hD4 : 0 < d * (α + 1) - d * ρ ^ 2 := by nlinarith
  have hnum : 0 < (d - 2) * (c * α) - 2 * ρ := by linarith
  have hnum4 : 0 < d * (c * α) - 2 * ρ := by nlinarith [mul_pos hc0 hα]
  have hu1 : 0 < α * (d * (1 + ρ)) := mul_pos hα (mul_pos hd0 (by linarith))
  obtain ⟨σlo, hσlodef⟩ : ∃ σlo : ℝ,
      σlo = ((d - 2) * (c * α) - 2 * ρ) / (c * α * ((d - 2) * (α + 1) - d * ρ ^ 2)) := ⟨_, rfl⟩
  have hlo0 : 0 < σlo := by rw [hσlodef]; exact div_pos hnum (mul_pos hcα hD3)
  have hlom : σlo * (c * α * ((d - 2) * (α + 1) - d * ρ ^ 2)) = (d - 2) * (c * α) - 2 * ρ := by
    rw [hσlodef]; exact div_mul_cancel₀ _ (mul_pos hcα hD3).ne'
  -- `σ_lo < 2 / (α d (1 + ρ))`, which is `qc ρ > 0`
  have hlt1 : σlo < 2 / (α * (d * (1 + ρ))) := by
    rw [hσlodef, div_lt_div_iff₀ (mul_pos hcα hD3) hu1]
    have e : 2 * (c * α * ((d - 2) * (α + 1) - d * ρ ^ 2))
        - ((d - 2) * (c * α) - 2 * ρ) * (α * (d * (1 + ρ))) = α * qc d c α ρ := by
      rw [qc]; ring
    have := mul_pos hα hq
    linarith
  -- `σ_lo < 1 / (α + 1)`, by Fact 3
  have hlt2 : σlo < 1 / (α + 1) := by
    rw [hσlodef, div_lt_div_iff₀ (mul_pos hcα hD3) hα1]
    have e : 1 * (c * α * ((d - 2) * (α + 1) - d * ρ ^ 2))
        - ((d - 2) * (c * α) - 2 * ρ) * (α + 1) = ρ * (2 * (α + 1) - c * α * d * ρ) := by ring
    have := mul_pos hρ0 (by linarith : (0:ℝ) < 2 * (α + 1) - c * α * d * ρ)
    linarith
  -- `σ_lo < σ_1`, by Fact 3
  have hlt3 : σlo < (d * (c * α) - 2 * ρ) / (c * α * (d * (α + 1) - d * ρ ^ 2)) := by
    rw [hσlodef, div_lt_div_iff₀ (mul_pos hcα hD3) (mul_pos hcα hD4)]
    have e : (d * (c * α) - 2 * ρ) * (c * α * ((d - 2) * (α + 1) - d * ρ ^ 2))
        - ((d - 2) * (c * α) - 2 * ρ) * (c * α * (d * (α + 1) - d * ρ ^ 2))
        = c * α * (2 * ρ * (2 * (α + 1) - c * α * d * ρ)) := by ring
    have : 0 < c * α * (2 * ρ * (2 * (α + 1) - c * α * d * ρ)) :=
      mul_pos hcα (mul_pos (mul_pos two_pos hρ0) (by linarith))
    linarith
  obtain ⟨σ, hσlo, hσhi⟩ := exists_between (lt_min hlt1 (lt_min hlt2 hlt3))
  have hσ0 : 0 < σ := lt_trans hlo0 hσlo
  have hσ1 := lt_of_lt_of_le hσhi (min_le_left _ _)
  have hσ2 := lt_of_lt_of_le hσhi (le_trans (min_le_right _ _) (min_le_left _ _))
  have hσ3 := lt_of_lt_of_le hσhi (le_trans (min_le_right _ _) (min_le_right _ _))
  rw [lt_div_iff₀ hu1] at hσ1
  rw [lt_div_iff₀ hα1] at hσ2
  rw [lt_div_iff₀ (mul_pos hcα hD4)] at hσ3
  have hσlo' : (d - 2) * (c * α) - 2 * ρ < σ * (c * α * ((d - 2) * (α + 1) - d * ρ ^ 2)) := by
    rw [← hlom]; exact mul_lt_mul_of_pos_right hσlo (mul_pos hcα hD3)
  have h2a : α * σ * (d * (1 + ρ)) < 2 := by linarith
  refine admissible_of_reduced (c := c) (ζ := 1) (ρ := ρ) (σ := σ) hd hγ₁ hγ₂ hα hcγ
    zero_lt_one le_rfl hρ0 hσ0 h1a h1b h2a (by linarith) ?_ ?_ ?_
  · linarith
  · linarith
  · nlinarith [mul_lt_mul_of_pos_right h2a hα1]

/-- Case 1b: `ρ_b ≤ c α (d - 2) / 2` and `α < T`. -/
theorem admissible_case1b {d γ α : ℝ} (hd : 2 < d) (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hα : 0 < α)
    (h : 2 ≤ α * (d - 2)) (hρb : rhoB γ ≤ 2 * (γ - 1) / γ * α * (d - 2) / 2)
    (hT : α < threshold d γ) : Admissible d γ α := by
  have hγ : 0 < γ := by linarith
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 2 * (γ - 1) / γ := ⟨_, rfl⟩
  rw [← hcdef] at hρb
  have hc0 : 0 < c := by rw [hcdef]; exact div_pos (mul_pos two_pos (by linarith)) hγ
  have hc1 : c < 1 := by rw [hcdef, div_lt_one hγ]; linarith
  have hcγ : c * γ = 2 * (γ - 1) := by rw [hcdef]; exact div_mul_cancel₀ _ hγ.ne'
  obtain ⟨ρ, hρ0, hρlt, hq⟩ :=
    exists_rho hd hγ₁ hγ₂ h hc0 hc1 (qc_rhoB_pos hd hγ₁ hγ₂ hcdef hT)
  exact admissible_of_window hd hγ₁ hγ₂ hα h hc0 hc1 hcγ hρ0 hρlt (by linarith) hq

/-! ## Theorem A -/

/-- Theorem A: Lemma 2.1 in the range the printed bound describes. -/
theorem admissible_of_lt_threshold {d γ α : ℝ} (hd : 2 < d) (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hα : 0 < α) (h : α < threshold d γ) : Admissible d γ α := by
  rcases lt_or_ge (α * (d - 2)) 2 with h0 | h1
  · exact admissible_case0 hd hγ₁ hγ₂ hα h0
  · rcases lt_or_ge (2 * (γ - 1) / γ * α * (d - 2) / 2) (rhoB γ) with ha | hb
    · exact admissible_case1a hd hγ₁ hγ₂ hα h1 ha
    · exact admissible_case1b hd hγ₁ hγ₂ hα h1 hb h

end Papers.GomesPimentelSanchezMorgado2015.ParameterLemma

namespace SubquadraticMFGParameters.Theorems

/-- Lemma 2.1, in the range the printed bound describes. -/
theorem admissible_of_lt_threshold {d γ α : ℝ} (hd : 2 < d) (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hα : 0 < α) (h : α < threshold d γ) : Admissible d γ α :=
  Papers.GomesPimentelSanchezMorgado2015.ParameterLemma.admissible_of_lt_threshold hd hγ₁ hγ₂ hα h

/-- The remark after Lemma 2.1. -/
theorem two_div_lt_threshold {d γ : ℝ} (hd : 2 < d) (hγ₁ : 1 < γ) (hγ₂ : γ < 2) :
    2 / (d - 2) < threshold d γ :=
  Papers.GomesPimentelSanchezMorgado2015.ParameterLemma.two_div_lt_threshold hd hγ₁ hγ₂

end SubquadraticMFGParameters.Theorems
