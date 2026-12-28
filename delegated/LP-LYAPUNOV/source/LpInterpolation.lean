import LpSpaces.LpGlobal

/-!
# Log-convexity of `p ↦ log ‖f‖_p` and the Lyapunov interpolation inequality

This module establishes the **Lyapunov interpolation inequality**: for a
measurable function `f` and finite exponents `p₀, p₁`, with `θ ∈ [0,1]` and
an intermediate exponent `p_θ` satisfying
`1/p_θ = (1-θ)/p₀ + θ/p₁`,
we have
`‖f‖_{p_θ} ≤ ‖f‖_{p₀}^{1-θ} · ‖f‖_{p₁}^{θ}`.

Equivalently, `1/p ↦ log ‖f‖_p` is convex on `(0, ∞)`.

This is a strengthening of exponent monotonicity (which requires a probability
or finite measure); log-convexity holds for **any** measure. It is the
gateway to Riesz–Thorin interpolation (Tier 4.2).

## Main theorems

* `eLpNorm_lyapunov`: the Lyapunov inequality for Mathlib's `eLpNorm`
  (arbitrary measure space, any target `NormedAddCommGroup F`).
* `MemLp.interp`: the membership corollary
  `f ∈ Lp₀ ∩ Lp₁ ⟹ f ∈ Lp_θ`.
* `eLpNormOn_lyapunov`, `memLpOn_interp`: the `eLpNormOn` / `MemLpOn` forms
  on measurable sets in ℝ^d.
* `eLpNormGlobal_lyapunov`, `memLpGlobal_interp`: the global `eLpNormGlobal`
  form on all of ℝ^d.

## Proof strategy

The argument uses the binary Hölder inequality
`∫ f^a · g^b ≤ (∫ f)^a · (∫ g)^b` when `a + b = 1` and `a, b ≥ 0`
(`ENNReal.lintegral_mul_norm_pow_le`). We apply it with
`f(x) = ‖f(x)‖ₑ^{p₀}`, `g(x) = ‖f(x)‖ₑ^{p₁}`, weights
`α = (1-θ) p_θ / p₀` and `β = θ p_θ / p₁`, verify `α + β = 1`, and
simplify using `‖f x‖ₑ^{α·p₀} · ‖f x‖ₑ^{β·p₁} = ‖f x‖ₑ^{p_θ}`.
Raising the resulting inequality to `1/p_θ` gives the statement.

## Scope

We handle the fully finite case `p₀, p₁ ≠ ∞`. The endpoint `p₁ = ∞`
inequality `‖f‖_{p_θ} ≤ ‖f‖_{p₀}^{1-θ} · ‖f‖_∞^{θ}` is true but requires a
separate argument (pointwise `‖f(x)‖ ≤ ‖f‖_∞` a.e., then raise to a power);
it is not formalized in this file.
-/

noncomputable section

open MeasureTheory Metric Set Filter Bornology
open scoped ENNReal NNReal Topology

namespace LpSpaces

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ## Generic measure-theoretic Lyapunov inequality -/

section General

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
  {F : Type*} [NormedAddCommGroup F]

/-- **Lyapunov / log-convexity inequality.** For `0 < p₀, p₁ < ∞`,
`θ ∈ [0,1]`, and an intermediate exponent `p_θ` with
`1/p_θ = (1-θ)/p₀ + θ/p₁`:
`‖f‖_{p_θ} ≤ ‖f‖_{p₀}^{1-θ} · ‖f‖_{p₁}^θ`.

The finite-exponent case: all three exponents are strictly between
`0` and `∞`. The `p₁ = ∞` endpoint is not handled here. -/
theorem eLpNorm_lyapunov
    {p₀ p₁ p_θ : ℝ≥0∞} {f : α → F}
    (hp₀ : p₀ ≠ 0) (hp₀_top : p₀ ≠ ⊤)
    (hp₁ : p₁ ≠ 0) (hp₁_top : p₁ ≠ ⊤)
    (hp_θ : p_θ ≠ 0) (hp_θ_top : p_θ ≠ ⊤)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ_le : θ ≤ 1)
    (hp_rel : 1 / p_θ.toReal = (1 - θ) / p₀.toReal + θ / p₁.toReal)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p_θ μ ≤
      (eLpNorm f p₀ μ) ^ (1 - θ) * (eLpNorm f p₁ μ) ^ θ := by
  -- Positivity of toReal
  have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos hp₀ hp₀_top
  have hp₁_pos : 0 < p₁.toReal := ENNReal.toReal_pos hp₁ hp₁_top
  have hp_θ_pos : 0 < p_θ.toReal := ENNReal.toReal_pos hp_θ hp_θ_top
  have hθ' : (0 : ℝ) ≤ 1 - θ := by linarith
  -- Define the Hölder weights a, b (avoid `α` which clashes with universes)
  set a : ℝ := (1 - θ) * p_θ.toReal / p₀.toReal with ha_def
  set b : ℝ := θ * p_θ.toReal / p₁.toReal with hb_def
  have ha_nn : 0 ≤ a :=
    div_nonneg (mul_nonneg hθ' hp_θ_pos.le) hp₀_pos.le
  have hb_nn : 0 ≤ b :=
    div_nonneg (mul_nonneg hθ hp_θ_pos.le) hp₁_pos.le
  -- a + b = 1
  have hab : a + b = 1 := by
    have h1 : a + b = p_θ.toReal * ((1 - θ) / p₀.toReal + θ / p₁.toReal) := by
      simp only [ha_def, hb_def]; field_simp
    rw [h1, ← hp_rel]
    field_simp
  -- a * p₀ + b * p₁ = p_θ
  have hab_p : a * p₀.toReal + b * p₁.toReal = p_θ.toReal := by
    simp only [ha_def, hb_def]
    field_simp
    ring
  -- Let g(x) = ‖f(x)‖ₑ
  set g : α → ℝ≥0∞ := fun x => ‖f x‖ₑ with g_def
  have hg_meas : AEMeasurable g μ := hf.enorm
  have hG₀ : AEMeasurable (fun x => g x ^ p₀.toReal) μ := hg_meas.pow_const _
  have hG₁ : AEMeasurable (fun x => g x ^ p₁.toReal) μ := hg_meas.pow_const _
  -- Binary Hölder (ENNReal.lintegral_mul_norm_pow_le)
  have hHolder :=
    ENNReal.lintegral_mul_norm_pow_le (μ := μ) hG₀ hG₁ ha_nn hb_nn hab
  -- Rewrite the LHS of the Hölder integrand to ‖f x‖ₑ^{p_θ}
  have hLHS :
      ∫⁻ x, (g x ^ p₀.toReal) ^ a * (g x ^ p₁.toReal) ^ b ∂μ
        = ∫⁻ x, g x ^ p_θ.toReal ∂μ := by
    refine lintegral_congr (fun x => ?_)
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_add_of_nonneg _ _
          (mul_nonneg hp₀_pos.le ha_nn) (mul_nonneg hp₁_pos.le hb_nn)]
    have hsum : p₀.toReal * a + p₁.toReal * b = p_θ.toReal := by
      linarith [hab_p, mul_comm a p₀.toReal, mul_comm b p₁.toReal]
    rw [hsum]
  -- Compute the two integrals in terms of eLpNorm
  -- ∫ g^{p₀} = (eLpNorm f p₀ μ)^{p₀}
  have hint₀ : ∫⁻ x, g x ^ p₀.toReal ∂μ =
      (eLpNorm f p₀ μ) ^ p₀.toReal := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp₀_top,
        ← ENNReal.rpow_mul,
        one_div, inv_mul_cancel₀ hp₀_pos.ne', ENNReal.rpow_one]
  have hint₁ : ∫⁻ x, g x ^ p₁.toReal ∂μ =
      (eLpNorm f p₁ μ) ^ p₁.toReal := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₁ hp₁_top,
        ← ENNReal.rpow_mul,
        one_div, inv_mul_cancel₀ hp₁_pos.ne', ENNReal.rpow_one]
  -- Combine Hölder + rewrites
  have hHolder2 :
      ∫⁻ x, g x ^ p_θ.toReal ∂μ ≤
        ((eLpNorm f p₀ μ) ^ p₀.toReal) ^ a *
          ((eLpNorm f p₁ μ) ^ p₁.toReal) ^ b := by
    calc ∫⁻ x, g x ^ p_θ.toReal ∂μ
        = ∫⁻ x, (g x ^ p₀.toReal) ^ a * (g x ^ p₁.toReal) ^ b ∂μ := hLHS.symm
      _ ≤ (∫⁻ x, g x ^ p₀.toReal ∂μ) ^ a *
            (∫⁻ x, g x ^ p₁.toReal ∂μ) ^ b := hHolder
      _ = ((eLpNorm f p₀ μ) ^ p₀.toReal) ^ a *
            ((eLpNorm f p₁ μ) ^ p₁.toReal) ^ b := by
          rw [hint₀, hint₁]
  -- Raise both sides to the power 1/p_θ
  have hpθ_inv_nn : (0 : ℝ) ≤ 1 / p_θ.toReal :=
    div_nonneg zero_le_one hp_θ_pos.le
  have hpow := ENNReal.rpow_le_rpow hHolder2 hpθ_inv_nn
  -- LHS after raising = eLpNorm f p_θ μ
  have hLHS_pow :
      (∫⁻ x, g x ^ p_θ.toReal ∂μ) ^ (1 / p_θ.toReal) =
        eLpNorm f p_θ μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_θ hp_θ_top]
  rw [hLHS_pow] at hpow
  -- Simplify the RHS.
  -- a · p₀ / p_θ = 1 - θ (by definition of a), similarly b · p₁ / p_θ = θ.
  have hap₀_pθ : a * p₀.toReal / p_θ.toReal = 1 - θ := by
    simp only [ha_def]
    field_simp
  have hbp₁_pθ : b * p₁.toReal / p_θ.toReal = θ := by
    simp only [hb_def]
    field_simp
  have hRHS_pow :
      (((eLpNorm f p₀ μ) ^ p₀.toReal) ^ a *
          ((eLpNorm f p₁ μ) ^ p₁.toReal) ^ b) ^ (1 / p_θ.toReal) =
        (eLpNorm f p₀ μ) ^ (1 - θ) * (eLpNorm f p₁ μ) ^ θ := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpθ_inv_nn,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    -- Left exponent: p₀ * (a * (1/p_θ)) = 1 - θ
    -- Right exponent: p₁ * (b * (1/p_θ)) = θ
    have hL : p₀.toReal * (a * (1 / p_θ.toReal)) = 1 - θ := by
      rw [mul_one_div, ← mul_div_assoc, mul_comm p₀.toReal a]; exact hap₀_pθ
    have hR : p₁.toReal * (b * (1 / p_θ.toReal)) = θ := by
      rw [mul_one_div, ← mul_div_assoc, mul_comm p₁.toReal b]; exact hbp₁_pθ
    rw [hL, hR]
  rw [hRHS_pow] at hpow
  exact hpow

/-- **Membership interpolation (Lyapunov).** If `f ∈ Lp₀(μ) ∩ Lp₁(μ)` for
finite exponents `0 < p₀, p₁ < ∞`, then `f ∈ Lp_θ(μ)` for any `p_θ` with
`1/p_θ = (1-θ)/p₀ + θ/p₁` (and `0 ≤ θ ≤ 1`). -/
theorem MemLp.interp
    {p₀ p₁ p_θ : ℝ≥0∞} {f : α → F}
    (hp₀ : p₀ ≠ 0) (hp₀_top : p₀ ≠ ⊤)
    (hp₁ : p₁ ≠ 0) (hp₁_top : p₁ ≠ ⊤)
    (hp_θ : p_θ ≠ 0) (hp_θ_top : p_θ ≠ ⊤)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ_le : θ ≤ 1)
    (hp_rel : 1 / p_θ.toReal = (1 - θ) / p₀.toReal + θ / p₁.toReal)
    (hf₀ : MemLp f p₀ μ) (hf₁ : MemLp f p₁ μ) :
    MemLp f p_θ μ := by
  refine ⟨hf₀.1, ?_⟩
  have h := eLpNorm_lyapunov hp₀ hp₀_top hp₁ hp₁_top hp_θ hp_θ_top hθ hθ_le hp_rel hf₀.1
  have h₀ : eLpNorm f p₀ μ < ⊤ := hf₀.2
  have h₁ : eLpNorm f p₁ μ < ⊤ := hf₁.2
  have hθ' : (0 : ℝ) ≤ 1 - θ := by linarith
  have h_bound_lt :
      (eLpNorm f p₀ μ) ^ (1 - θ) * (eLpNorm f p₁ μ) ^ θ < ⊤ := by
    apply ENNReal.mul_lt_top
    · exact ENNReal.rpow_lt_top_of_nonneg hθ' h₀.ne
    · exact ENNReal.rpow_lt_top_of_nonneg hθ h₁.ne
  exact lt_of_le_of_lt h h_bound_lt

end General

/-! ## Lyapunov for `eLpNormOn` (finite-measure sets in ℝ^d) -/

/-- **Lyapunov inequality on a set.** For `0 < p₀, p₁, p_θ < ∞` with
`1/p_θ = (1-θ)/p₀ + θ/p₁`:
`‖f‖_{Lp_θ(Ω)} ≤ ‖f‖_{Lp₀(Ω)}^{1-θ} · ‖f‖_{Lp₁(Ω)}^θ`. -/
theorem eLpNormOn_lyapunov
    {p₀ p₁ p_θ : ℝ≥0∞} {f : E → ℝ} {Ω : Set E}
    (hp₀ : p₀ ≠ 0) (hp₀_top : p₀ ≠ ⊤)
    (hp₁ : p₁ ≠ 0) (hp₁_top : p₁ ≠ ⊤)
    (hp_θ : p_θ ≠ 0) (hp_θ_top : p_θ ≠ ⊤)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ_le : θ ≤ 1)
    (hp_rel : 1 / p_θ.toReal = (1 - θ) / p₀.toReal + θ / p₁.toReal)
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    eLpNormOn p_θ f Ω ≤
      (eLpNormOn p₀ f Ω) ^ (1 - θ) * (eLpNormOn p₁ f Ω) ^ θ := by
  show eLpNorm f p_θ (volume.restrict Ω) ≤ _
  exact eLpNorm_lyapunov hp₀ hp₀_top hp₁ hp₁_top hp_θ hp_θ_top hθ hθ_le hp_rel hf

/-- **Membership interpolation on a set.** If `f ∈ Lp₀(Ω) ∩ Lp₁(Ω)` then
`f ∈ Lp_θ(Ω)` for any intermediate exponent. -/
theorem memLpOn_interp
    {p₀ p₁ p_θ : ℝ≥0∞} {f : E → ℝ} {Ω : Set E}
    (hp₀ : p₀ ≠ 0) (hp₀_top : p₀ ≠ ⊤)
    (hp₁ : p₁ ≠ 0) (hp₁_top : p₁ ≠ ⊤)
    (hp_θ : p_θ ≠ 0) (hp_θ_top : p_θ ≠ ⊤)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ_le : θ ≤ 1)
    (hp_rel : 1 / p_θ.toReal = (1 - θ) / p₀.toReal + θ / p₁.toReal)
    (hf₀ : MemLpOn p₀ f Ω) (hf₁ : MemLpOn p₁ f Ω) :
    MemLpOn p_θ f Ω :=
  MemLp.interp hp₀ hp₀_top hp₁ hp₁_top hp_θ hp_θ_top hθ hθ_le hp_rel hf₀ hf₁

/-! ## Lyapunov for `eLpNormGlobal` (all of ℝ^d) -/

/-- **Lyapunov inequality, global form.** For `0 < p₀, p₁, p_θ < ∞` with
`1/p_θ = (1-θ)/p₀ + θ/p₁`:
`‖f‖_{Lp_θ(ℝ^d)} ≤ ‖f‖_{Lp₀(ℝ^d)}^{1-θ} · ‖f‖_{Lp₁(ℝ^d)}^θ`. -/
theorem eLpNormGlobal_lyapunov
    {p₀ p₁ p_θ : ℝ≥0∞} {f : E → ℝ}
    (hp₀ : p₀ ≠ 0) (hp₀_top : p₀ ≠ ⊤)
    (hp₁ : p₁ ≠ 0) (hp₁_top : p₁ ≠ ⊤)
    (hp_θ : p_θ ≠ 0) (hp_θ_top : p_θ ≠ ⊤)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ_le : θ ≤ 1)
    (hp_rel : 1 / p_θ.toReal = (1 - θ) / p₀.toReal + θ / p₁.toReal)
    (hf : AEStronglyMeasurable f volume) :
    eLpNormGlobal p_θ f ≤
      (eLpNormGlobal p₀ f) ^ (1 - θ) * (eLpNormGlobal p₁ f) ^ θ := by
  show eLpNorm f p_θ volume ≤ _
  exact eLpNorm_lyapunov hp₀ hp₀_top hp₁ hp₁_top hp_θ hp_θ_top hθ hθ_le hp_rel hf

/-- **Membership interpolation, global form.** If `f ∈ Lp₀(ℝ^d) ∩ Lp₁(ℝ^d)`
then `f ∈ Lp_θ(ℝ^d)` for any intermediate exponent. -/
theorem memLpGlobal_interp
    {p₀ p₁ p_θ : ℝ≥0∞} {f : E → ℝ}
    (hp₀ : p₀ ≠ 0) (hp₀_top : p₀ ≠ ⊤)
    (hp₁ : p₁ ≠ 0) (hp₁_top : p₁ ≠ ⊤)
    (hp_θ : p_θ ≠ 0) (hp_θ_top : p_θ ≠ ⊤)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ_le : θ ≤ 1)
    (hp_rel : 1 / p_θ.toReal = (1 - θ) / p₀.toReal + θ / p₁.toReal)
    (hf₀ : MemLpGlobal p₀ f) (hf₁ : MemLpGlobal p₁ f) :
    MemLpGlobal p_θ f :=
  MemLp.interp hp₀ hp₀_top hp₁ hp₁_top hp_θ hp_θ_top hθ hθ_le hp_rel hf₀ hf₁

end LpSpaces
