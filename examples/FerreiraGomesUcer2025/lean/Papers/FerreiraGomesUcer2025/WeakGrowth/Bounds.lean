/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.WeakGrowth.Regularity

/-!
# Growth of the regularized Hamiltonian

This file proves `prop:boundsHepsilon` of Ferreira, Gomes and Üçer (paper, lines 1781–1818):
for `0 < ε ≤ 1` the regularized Hamiltonian `H^ε` and its momentum derivative `D_pH^ε` satisfy
the simple power-growth bounds (A2), with the exponents `α`, `β` of the weak-growth assumption
(A4). The constant of the zero-momentum upper bound and of the lower bound does not depend on
`ε`; only the constant of the bound on `D_pH^ε` does, and it blows up as `ε → 0`.

The proof follows the paper's.

* (eq:H-epsilon.upper): test the infimum at `q = p`, giving `H^ε(x,p,m) ≤ K(p)/ε + H(x,0,m)`,
  and bound `H(x,0,m)` by (A4.1) (`ae_regHamiltonian_le_kernel`). At `p = 0` this is the
  zero-momentum bound with the constant of (A4) itself (`ae_regHamiltonian_zero_le`). The paper
  then absorbs `|p|/ε` into `|p|^α/ε` by Young's inequality; that form of the bound is not used
  later, so it is left in the form `K(p)/ε`.
* (H-inf-conv-lower) and (eq:H-epsilon.lower.uniform): at the minimizer `q*`,
  `H^ε = H(x,p−q*,m) + K(q*)/ε ≥ ‖p−q*‖^α/C − C(m^β+1) + ‖q*‖^α`, by (A4.3), `ε ≤ 1` and
  `K(q) ≥ ‖q‖^α`; and `max{‖q*‖, ‖p−q*‖} ≥ ‖p‖/2` gives
  `‖p−q*‖^α/C + ‖q*‖^α ≥ ‖p‖^α/(2^α(C+1))` (`lower_combine`). The uniform constant is
  `uniformConst C α = 2^α(C+1)`.
* (eq:DpHdelta.upper): the first inclusion of (eq:inf-conv.diff-relation1) gives
  `|D_pH^ε| ≤ (1 + α|q^ε|^{α−1})/ε`, and (eq:q-epsilon-estimate) bounds `|q^ε|` linearly in
  `|p|` and `m^{β/α}` (`ae_euclNorm_regMinimizer_le`, in `Minimizer.lean`). Raising it to the
  power `α − 1` (`add_three_rpow_le`) gives `|D_pH^ε| ≤ C_ε(‖p‖^{α−1} + m^{β−β/α} + 1)`, with
  `C_ε = (1 + fluxConst d C α)/ε` (`norm_le_of_isSubgradient_of_le`).
* (eq:DpHdelta.dotp.minusH): the second inclusion of (eq:inf-conv.diff-relation1), at `p' = 0`,
  gives `D_pH^ε·p − H^ε(x,p,m) ≥ −H^ε(x,0,m) ≥ m^β/C − C` (`ae_regFlux_dot_sub_le`).

The norms: (A2) and (A4) use the supremum norm `‖·‖` of `Point d`, the kernel the Euclidean norm
`|·|` (`euclNorm`). The paper's `|p|` in (A4) is read as `‖p‖`, as in the challenge; the factor
`√d` between the two norms enters only `fluxConst`.

## Main declarations

* `uniformConst C α = 2^α(C+1)`: the constant of the two uniform bounds, and `fluxConst`,
  `regConst`: the constants of the flux bound and of (A2) for `H^ε`.
* `regHamiltonian_zero_momentum_upper`, `regHamiltonian_lower`: the two uniform bounds, for one
  `ε` with `0 < ε ≤ 1`, in exactly the shape of the fields `H_zero_momentum_upper` and `H_lower`
  of `HypothesisPowerGrowth`, with the constant `uniformConst hweak.C hweak.α`.
* `ae_norm_regFlux_le`: (eq:DpHdelta.upper).
* `ae_regFlux_dot_sub_le`: (eq:DpHdelta.dotp.minusH).
* `hypothesisPowerGrowth_regHamiltonian`: `HypothesisPowerGrowth (H^ε) (D_pH^ε)` with constant
  `regConst d C α ε` and the exponents `α`, `β` of (A4).
-/

open Filter Set Topology
open StationaryMFGChallenge StationaryMFGChallenge.Periodic StationaryMFGChallenge.Hamiltonian

namespace Papers.FerreiraGomesUcer2025.WeakGrowth

variable {d : ℕ}

/-! ## Elementary inequalities -/

/-- `(a + b)^r ≤ 2^r (a^r + b^r)` for `a, b, r ≥ 0`. -/
theorem add_rpow_le_two_rpow {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r) := by
  have h2 : (0 : ℝ) ≤ 2 ^ r := Real.rpow_nonneg (by norm_num) r
  rcases le_total a b with h | h
  · calc (a + b) ^ r ≤ (2 * b) ^ r := Real.rpow_le_rpow (by linarith) (by linarith) hr
      _ = 2 ^ r * b ^ r := Real.mul_rpow (by norm_num) hb
      _ ≤ 2 ^ r * (a ^ r + b ^ r) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ha r)) h2
  · calc (a + b) ^ r ≤ (2 * a) ^ r := Real.rpow_le_rpow (by linarith) (by linarith) hr
      _ = 2 ^ r * a ^ r := Real.mul_rpow (by norm_num) ha
      _ ≤ 2 ^ r * (a ^ r + b ^ r) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hb r)) h2

/-- `(a + b + c)^r ≤ 2^r 2^r (a^r + b^r + c^r)` for `a, b, c, r ≥ 0`. -/
theorem add_three_rpow_le {a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    (a + b + c) ^ r ≤ 2 ^ r * 2 ^ r * (a ^ r + b ^ r + c ^ r) := by
  have h2 : (0 : ℝ) ≤ 2 ^ r := Real.rpow_nonneg (by norm_num) r
  have hc' : c ^ r ≤ 2 ^ r * c ^ r :=
    le_mul_of_one_le_left (Real.rpow_nonneg hc r) (Real.one_le_rpow (by norm_num) hr)
  calc (a + b + c) ^ r ≤ 2 ^ r * ((a + b) ^ r + c ^ r) :=
        add_rpow_le_two_rpow (add_nonneg ha hb) hc hr
    _ ≤ 2 ^ r * (2 ^ r * (a ^ r + b ^ r) + 2 ^ r * c ^ r) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_rpow_le_two_rpow ha hb hr) hc') h2
    _ = 2 ^ r * 2 ^ r * (a ^ r + b ^ r + c ^ r) := by ring

/-- The last step of (eq:DpHdelta.upper): an affine bound with nonnegative coefficients is at
most `(1 + k(A + B + D))(P + M + 1)`. -/
theorem one_add_mul_le_mul {k A B D P M : ℝ} (hk : 0 ≤ k) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hM : 0 ≤ M) :
    1 + k * (A * P + B * M + D) ≤ (1 + k * (A + B + D)) * (P + M + 1) := by
  have h1 : 0 ≤ k * (A * (M + 1) + B * (P + 1) + D * (P + M)) :=
    mul_nonneg hk (add_nonneg (add_nonneg (mul_nonneg hA (by linarith))
      (mul_nonneg hB (by linarith))) (mul_nonneg hD (by linarith)))
  have e : (1 + k * (A + B + D)) * (P + M + 1)
      = 1 + k * (A * P + B * M + D) + (P + M) + k * (A * (M + 1) + B * (P + 1) + D * (P + M)) := by
    ring
  linarith

/-- The splitting of the lower bound (paper, lines 1810–1814): if `‖p‖ ≤ a + b` with
`a, b ≥ 0`, then `a^α/C + b^α ≥ ‖p‖^α/(2^α(C+1))`. Here `a = ‖p − q*‖` and `b = ‖q*‖`, and the
paper's observation is `max{a, b} ≥ ‖p‖/2`. -/
theorem lower_combine {C α s a b : ℝ} (hC : 0 < C) (hα : 0 ≤ α) (hs : 0 ≤ s) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hsab : s ≤ a + b) :
    s ^ α / (2 ^ α * (C + 1)) ≤ a ^ α / C + b ^ α := by
  have hpos : 0 < 2 ^ α * (C + 1) := mul_pos (Real.rpow_pos_of_pos (by norm_num) α) (by linarith)
  have hu : 0 ≤ a ^ α := Real.rpow_nonneg ha α
  have hv : 0 ≤ b ^ α := Real.rpow_nonneg hb α
  have h1 : s ^ α ≤ 2 ^ α * (a ^ α + b ^ α) :=
    (Real.rpow_le_rpow hs hsab hα).trans (add_rpow_le_two_rpow ha hb hα)
  have e : (a ^ α / C + b ^ α) * (C + 1) = a ^ α + b ^ α + (a ^ α / C + b ^ α * C) := by
    field_simp
    ring
  have h2 : a ^ α + b ^ α ≤ (a ^ α / C + b ^ α) * (C + 1) := by
    have : 0 ≤ a ^ α / C + b ^ α * C := add_nonneg (div_nonneg hu hC.le) (mul_nonneg hv hC.le)
    linarith
  rw [div_le_iff₀ hpos]
  calc s ^ α ≤ 2 ^ α * (a ^ α + b ^ α) := h1
    _ ≤ 2 ^ α * ((a ^ α / C + b ^ α) * (C + 1)) :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by norm_num) α)
    _ = (a ^ α / C + b ^ α) * (2 ^ α * (C + 1)) := by ring

/-- Enlarging the constant weakens the zero-momentum bound `-y/C + C`. -/
theorem neg_div_add_le_of_le {y C C' : ℝ} (hy : 0 ≤ y) (hC : 0 < C) (h : C ≤ C') :
    -y / C + C ≤ -y / C' + C' := by
  have := div_le_div_of_nonneg_left hy hC h
  rw [neg_div, neg_div]
  linarith

/-- Enlarging the constant weakens the lower bound `z/C - C w`. -/
theorem div_sub_mul_le_of_le {z w C C' : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (hC : 0 < C)
    (h : C ≤ C') : z / C' - C' * w ≤ z / C - C * w := by
  have h1 := div_le_div_of_nonneg_left hz hC h
  have h2 := mul_le_mul_of_nonneg_right h hw
  linarith

/-! ## The constants -/

/-- The constant of the two bounds of `H^ε` that hold uniformly in `0 < ε ≤ 1`, the zero-momentum
upper bound and the lower bound: `2^α(C+1)`, from (eq:H-epsilon.lower.uniform). -/
noncomputable def uniformConst (C α : ℝ) : ℝ := 2 ^ α * (C + 1)

theorem uniformConst_pos {C α : ℝ} (hC : 0 < C) : 0 < uniformConst C α :=
  mul_pos (Real.rpow_pos_of_pos (by norm_num) α) (by linarith)

/-- The constant of (A4) is at most the uniform constant. -/
theorem le_uniformConst {C α : ℝ} (hC : 0 < C) (hα : 0 ≤ α) : C ≤ uniformConst C α := by
  have h1 : (1 : ℝ) ≤ 2 ^ α := Real.one_le_rpow (by norm_num) hα
  have : C + 1 ≤ 2 ^ α * (C + 1) := le_mul_of_one_le_left (by linarith) h1
  unfold uniformConst
  linarith

/-- The `ε`-free part of the flux constant in (eq:DpHdelta.upper): with `r = α − 1`,
`α 2^r 2^r ((2^{1/α}√d)^r + (C^{1/α})^r + ((2C+1)^{1/α})^r)`. The flux bound is
`(1 + fluxConst d C α)/ε`. -/
noncomputable def fluxConst (d : ℕ) (C α : ℝ) : ℝ :=
  α * (2 ^ (α - 1) * 2 ^ (α - 1)) *
    ((2 ^ α⁻¹ * √(d : ℝ)) ^ (α - 1) + (C ^ α⁻¹) ^ (α - 1) + ((2 * C + 1) ^ α⁻¹) ^ (α - 1))

/-- The constant `C_ε` of (A2) for `H^ε`: the larger of the uniform constant and the flux
constant `(1 + fluxConst d C α)/ε`. -/
noncomputable def regConst (d : ℕ) (C α ε : ℝ) : ℝ :=
  max (uniformConst C α) ((1 + fluxConst d C α) / ε)

/-! ## The flux bound on one slice -/

/-- (eq:DpHdelta.upper) for a vector `g` with `ε g ∈ ∂K(q)` and `q` bounded as in
(eq:q-epsilon-estimate): `‖g‖ ≤ (1 + fluxConst d C α)/ε · (‖p‖^{α−1} + m^{β−β/α} + 1)`. The
first factor is `|g| ≤ (1 + α|q|^{α−1})/ε` (paper, line 1806). -/
theorem norm_le_of_isSubgradient_of_le {C α β ε m : ℝ} {g q p : Point d} (hα : 1 < α)
    (hC : 0 < C) (hε : 0 < ε) (hm : 0 < m) (hg : IsSubgradient (kernel α) (ε • g) q)
    (hq : euclNorm q ≤ 2 ^ α⁻¹ * euclNorm p + C ^ α⁻¹ * m ^ (β / α) + (2 * C + 1) ^ α⁻¹) :
    ‖g‖ ≤ (1 + fluxConst d C α) / ε * (‖p‖ ^ (α - 1) + m ^ (β - β / α) + 1) := by
  have hr : 0 ≤ α - 1 := by linarith
  have hα0 : 0 < α := by linarith
  -- The first inclusion bounds `ε|g|`.
  have h1 : ε * euclNorm g ≤ 1 + α * euclNorm q ^ (α - 1) := by
    have := euclNorm_le_of_isSubgradient_kernel hα hg
    rwa [euclNorm_smul, abs_of_pos hε] at this
  -- The bound on `|q|` in the supremum norm of `p`.
  have h2r : (0 : ℝ) ≤ 2 ^ α⁻¹ := Real.rpow_nonneg (by norm_num) _
  have hA0 : 0 ≤ 2 ^ α⁻¹ * √(d : ℝ) := mul_nonneg h2r (Real.sqrt_nonneg _)
  have ha0 : 0 ≤ 2 ^ α⁻¹ * √(d : ℝ) * ‖p‖ := mul_nonneg hA0 (norm_nonneg _)
  have hCr : 0 ≤ C ^ α⁻¹ := Real.rpow_nonneg hC.le _
  have hmr : 0 ≤ m ^ (β / α) := Real.rpow_nonneg hm.le _
  have hb0 : 0 ≤ C ^ α⁻¹ * m ^ (β / α) := mul_nonneg hCr hmr
  have hc0 : 0 ≤ (2 * C + 1) ^ α⁻¹ := Real.rpow_nonneg (by linarith) _
  have hq2 : euclNorm q
      ≤ 2 ^ α⁻¹ * √(d : ℝ) * ‖p‖ + C ^ α⁻¹ * m ^ (β / α) + (2 * C + 1) ^ α⁻¹ := by
    have := mul_le_mul_of_nonneg_left (euclNorm_le_sqrt_mul_norm p) h2r
    rw [← mul_assoc] at this
    linarith
  have hexp : β / α * (α - 1) = β - β / α := by
    rw [mul_sub, mul_one, div_mul_cancel₀ β hα0.ne']
  -- Raise it to the power `α − 1`.
  have h3 : euclNorm q ^ (α - 1) ≤ 2 ^ (α - 1) * 2 ^ (α - 1) *
      ((2 ^ α⁻¹ * √(d : ℝ)) ^ (α - 1) * ‖p‖ ^ (α - 1)
        + (C ^ α⁻¹) ^ (α - 1) * m ^ (β - β / α) + ((2 * C + 1) ^ α⁻¹) ^ (α - 1)) := by
    calc euclNorm q ^ (α - 1)
        ≤ (2 ^ α⁻¹ * √(d : ℝ) * ‖p‖ + C ^ α⁻¹ * m ^ (β / α) + (2 * C + 1) ^ α⁻¹) ^ (α - 1) :=
          Real.rpow_le_rpow (euclNorm_nonneg q) hq2 hr
      _ ≤ 2 ^ (α - 1) * 2 ^ (α - 1) * ((2 ^ α⁻¹ * √(d : ℝ) * ‖p‖) ^ (α - 1)
            + (C ^ α⁻¹ * m ^ (β / α)) ^ (α - 1) + ((2 * C + 1) ^ α⁻¹) ^ (α - 1)) :=
          add_three_rpow_le ha0 hb0 hc0 hr
      _ = _ := by
          rw [Real.mul_rpow hA0 (norm_nonneg _), Real.mul_rpow hCr hmr, ← Real.rpow_mul hm.le,
            hexp]
  -- Collect the constants.
  have hk : 0 ≤ α * (2 ^ (α - 1) * 2 ^ (α - 1)) :=
    mul_nonneg hα0.le (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (by norm_num) _))
  have key : 1 + α * euclNorm q ^ (α - 1)
      ≤ (1 + fluxConst d C α) * (‖p‖ ^ (α - 1) + m ^ (β - β / α) + 1) := by
    have h4 := mul_le_mul_of_nonneg_left h3 hα0.le
    have h5 := one_add_mul_le_mul hk (Real.rpow_nonneg hA0 (α - 1))
      (Real.rpow_nonneg hCr (α - 1)) (Real.rpow_nonneg hc0 (α - 1))
      (Real.rpow_nonneg (norm_nonneg p) (α - 1)) (Real.rpow_nonneg hm.le (β - β / α))
    unfold fluxConst
    have e : α * (2 ^ (α - 1) * 2 ^ (α - 1) *
        ((2 ^ α⁻¹ * √(d : ℝ)) ^ (α - 1) * ‖p‖ ^ (α - 1)
          + (C ^ α⁻¹) ^ (α - 1) * m ^ (β - β / α) + ((2 * C + 1) ^ α⁻¹) ^ (α - 1)))
        = α * (2 ^ (α - 1) * 2 ^ (α - 1)) *
          ((2 ^ α⁻¹ * √(d : ℝ)) ^ (α - 1) * ‖p‖ ^ (α - 1)
            + (C ^ α⁻¹) ^ (α - 1) * m ^ (β - β / α) + ((2 * C + 1) ^ α⁻¹) ^ (α - 1)) := by
      ring
    linarith
  have hg' : euclNorm g ≤ (1 + α * euclNorm q ^ (α - 1)) / ε := by
    rw [le_div_iff₀ hε]
    linarith
  calc ‖g‖ ≤ euclNorm g := norm_le_euclNorm g
    _ ≤ (1 + α * euclNorm q ^ (α - 1)) / ε := hg'
    _ ≤ (1 + fluxConst d C α) * (‖p‖ ^ (α - 1) + m ^ (β - β / α) + 1) / ε :=
        div_le_div_of_nonneg_right key hε.le
    _ = (1 + fluxConst d C α) / ε * (‖p‖ ^ (α - 1) + m ^ (β - β / α) + 1) := by ring

/-! ## The bounds, for almost every `x` -/

section AE

variable {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}

/-- (eq:H-epsilon.upper), before Young's inequality: for a.e. `x` and every `ε > 0`,
`H^ε(x,p,m) ≤ K(p)/ε − m^β/C + C`, by testing the infimum at `q = p` (paper, line 1792). -/
theorem ae_regHamiltonian_le_kernel (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ ε, 0 < ε → ∀ p m, 0 < m →
      regHamiltonian H hweak.α ε x p m
        ≤ kernel hweak.α p / ε - m ^ hweak.β / hweak.C + hweak.C := by
  filter_upwards [ae_regHamiltonian_le hmon hweak, hweak.H_zero_momentum_upper]
    with x hle hz ε hε p m hm
  have h1 := hle ε hε p m p hm
  rw [sub_self] at h1
  have h2 := hz m hm
  rw [neg_div] at h2
  linarith

/-- The zero-momentum bound with the constant of (A4): for a.e. `x` and every `ε > 0`,
`H^ε(x,0,m) ≤ H(x,0,m) ≤ −m^β/C + C`, by testing the infimum at `q = 0`, where `K(0) = 0`. -/
theorem ae_regHamiltonian_zero_le (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ ε, 0 < ε → ∀ m, 0 < m →
      regHamiltonian H hweak.α ε x 0 m ≤ H x 0 m ∧
        regHamiltonian H hweak.α ε x 0 m ≤ -(m ^ hweak.β) / hweak.C + hweak.C := by
  filter_upwards [ae_regHamiltonian_le hmon hweak, hweak.H_zero_momentum_upper]
    with x hle hz ε hε m hm
  have h1 := hle ε hε 0 m 0 hm
  rw [sub_self, kernel_zero (by linarith [hweak.hα]), zero_div, add_zero] at h1
  exact ⟨h1, h1.trans (hz m hm)⟩

/-- (eq:H-epsilon.lower.uniform): for a.e. `x` and every `0 < ε ≤ 1`,
`H^ε(x,p,m) ≥ ‖p‖^α/c − c(m^β+1)` with `c = uniformConst C α`, independent of `ε`. At the
minimizer `q*`, (A4.3), `ε ≤ 1` and `K(q) ≥ ‖q‖^α` give (H-inf-conv-lower),
`H^ε ≥ ‖p−q*‖^α/C + ‖q*‖^α − C(m^β+1)`, and `lower_combine` splits `‖p‖^α`. -/
theorem ae_regHamiltonian_lower (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ ε, 0 < ε → ε ≤ 1 → ∀ p m, 0 < m →
      regHamiltonian H hweak.α ε x p m
        ≥ (‖p‖ ^ hweak.α) / uniformConst hweak.C hweak.α
          - uniformConst hweak.C hweak.α * (m ^ hweak.β + 1) := by
  have hα0 : 0 ≤ hweak.α := by linarith [hweak.hα]
  filter_upwards [ae_regHamiltonian_eq hmon hweak, hweak.H_lower] with x heq hlow ε hε hε1 p m hm
  set q := regMinimizer H hweak.α ε x p m
  rw [ge_iff_le, (heq ε hε p m hm).1]
  have hl := hlow (p - q) m hm
  have hK : ‖q‖ ^ hweak.α ≤ kernel hweak.α q / ε :=
    (norm_rpow_le_kernel hα0 q).trans (le_div_self (kernel_nonneg _ _) hε hε1)
  have hp : ‖p‖ ≤ ‖p - q‖ + ‖q‖ := by simpa using norm_add_le (p - q) q
  have hc := lower_combine hweak.hC hα0 (norm_nonneg p) (norm_nonneg _) (norm_nonneg _) hp
  have hCc := le_uniformConst (α := hweak.α) hweak.hC hα0
  have hm1 : 0 ≤ m ^ hweak.β + 1 := by linarith [Real.rpow_nonneg hm.le hweak.β]
  have h3 := mul_le_mul_of_nonneg_right hCc hm1
  have h4 : ‖p‖ ^ hweak.α / uniformConst hweak.C hweak.α
      ≤ ‖p - q‖ ^ hweak.α / hweak.C + ‖q‖ ^ hweak.α := hc
  linarith

/-- (eq:DpHdelta.upper): for a.e. `x` and every `0 < ε ≤ 1`,
`‖D_pH^ε(x,p,m)‖ ≤ (1 + fluxConst d C α)/ε · (‖p‖^{α−1} + m^{β−β/α} + 1)`, from the first
inclusion of (eq:inf-conv.diff-relation1) and (eq:q-epsilon-estimate). -/
theorem ae_norm_regFlux_le (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ ε, 0 < ε → ε ≤ 1 → ∀ p m, 0 < m →
      ‖regFlux H DpH hweak.α ε x p m‖
        ≤ (1 + fluxConst d hweak.C hweak.α) / ε
          * (‖p‖ ^ (hweak.α - 1) + m ^ (hweak.β - hweak.β / hweak.α) + 1) := by
  filter_upwards [ae_isSubgradient_kernel_regFlux hmon hweak,
    ae_euclNorm_regMinimizer_le hmon hweak] with x h1 h2 ε hε hε1 p m hm
  exact norm_le_of_isSubgradient_of_le hweak.hα hweak.hC hε hm (h1 ε hε p m hm)
    (h2 ε hε hε1 p m hm)

/-- (eq:DpHdelta.dotp.minusH): for a.e. `x` and every `ε > 0`,
`D_pH^ε(x,p,m)·p − H^ε(x,p,m) ≥ m^β/C − C`. The second inclusion of
(eq:inf-conv.diff-relation1) at `p' = 0` gives `D_pH^ε·p − H^ε(x,p,m) ≥ −H^ε(x,0,m)`, and the
zero-momentum bound finishes. -/
theorem ae_regFlux_dot_sub_le (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ ε, 0 < ε → ∀ p m, 0 < m →
      m ^ hweak.β / hweak.C - hweak.C
        ≤ regFlux H DpH hweak.α ε x p m ⬝ᵥ p - regHamiltonian H hweak.α ε x p m := by
  filter_upwards [ae_isSubgradient_regHamiltonian hmon hweak, ae_regHamiltonian_zero_le hmon hweak]
    with x hs hz ε hε p m hm
  have h1 := hs ε hε p m hm 0
  rw [zero_sub, dotProduct_neg] at h1
  have h2 := (hz ε hε m hm).2
  rw [neg_div] at h2
  linarith

/-! ## The two uniform bounds, in the shape of the fields of (A2) -/

/-- The zero-momentum upper bound for `H^ε` with the uniform constant, in exactly the shape of
the field `H_zero_momentum_upper` of `HypothesisPowerGrowth`. The constant
`uniformConst hweak.C hweak.α` does not depend on `ε`. -/
theorem regHamiltonian_zero_momentum_upper (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂cubeMeasure d, ∀ m, 0 < m →
      regHamiltonian H hweak.α ε x (0 : Point d) m
        ≤ -(m ^ hweak.β) / uniformConst hweak.C hweak.α + uniformConst hweak.C hweak.α := by
  filter_upwards [ae_regHamiltonian_zero_le hmon hweak] with x hz m hm
  exact (hz ε hε m hm).2.trans (neg_div_add_le_of_le (Real.rpow_nonneg hm.le _) hweak.hC
    (le_uniformConst hweak.hC (by linarith [hweak.hα])))

/-- The lower bound for `H^ε` with the uniform constant, for `0 < ε ≤ 1`, in exactly the shape
of the field `H_lower` of `HypothesisPowerGrowth` (eq:H-epsilon.lower.uniform). The constant
`uniformConst hweak.C hweak.α` does not depend on `ε`. -/
theorem regHamiltonian_lower (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
      regHamiltonian H hweak.α ε x p m
        ≥ (‖p‖ ^ hweak.α) / uniformConst hweak.C hweak.α
          - uniformConst hweak.C hweak.α * (m ^ hweak.β + 1) := by
  filter_upwards [ae_regHamiltonian_lower hmon hweak] with x hl p m hm
  exact hl ε hε hε1 p m hm

/-! ## The simple power-growth hypothesis for `H^ε` -/

theorem uniformConst_le_regConst (C α ε : ℝ) : uniformConst C α ≤ regConst d C α ε :=
  le_max_left _ _

/-- `prop:boundsHepsilon`: for `0 < ε ≤ 1`, `(H^ε, D_pH^ε)` satisfies the simple power-growth
assumption (A2) with the constant `C_ε = regConst d C α ε` and the exponents `α`, `β` of the
weak-growth assumption (A4). Its zero-momentum and lower bounds hold also with the constant
`uniformConst C α`, independent of `ε` (`regHamiltonian_zero_momentum_upper`,
`regHamiltonian_lower`). -/
noncomputable def hypothesisPowerGrowth_regHamiltonian (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    HypothesisPowerGrowth (regHamiltonian H hweak.α ε) (regFlux H DpH hweak.α ε) where
  C := regConst d hweak.C hweak.α ε
  α := hweak.α
  β := hweak.β
  hC := (uniformConst_pos hweak.hC).trans_le (uniformConst_le_regConst _ _ _)
  hα := hweak.hα
  hβ := hweak.hβ
  H_zero_momentum_upper := by
    filter_upwards [regHamiltonian_zero_momentum_upper hmon hweak hε] with x hz m hm
    exact (hz m hm).trans (neg_div_add_le_of_le (Real.rpow_nonneg hm.le _)
      (uniformConst_pos hweak.hC) (uniformConst_le_regConst _ _ _))
  DpH_upper := by
    filter_upwards [ae_norm_regFlux_le hmon hweak] with x hf p m hm
    have hP : 0 ≤ ‖p‖ ^ (hweak.α - 1) + m ^ (hweak.β - hweak.β / hweak.α) + 1 := by
      have := Real.rpow_nonneg (norm_nonneg p) (hweak.α - 1)
      have := Real.rpow_nonneg hm.le (hweak.β - hweak.β / hweak.α)
      linarith
    exact (hf ε hε hε1 p m hm).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hP)
  H_lower := by
    filter_upwards [regHamiltonian_lower hmon hweak hε hε1] with x hl p m hm
    have hm1 : 0 ≤ m ^ hweak.β + 1 := by linarith [Real.rpow_nonneg hm.le hweak.β]
    exact le_trans (div_sub_mul_le_of_le (Real.rpow_nonneg (norm_nonneg p) _) hm1
      (uniformConst_pos hweak.hC) (uniformConst_le_regConst _ _ _)) (hl p m hm)

/-- The constant of `hypothesisPowerGrowth_regHamiltonian` is `regConst`. -/
@[simp] theorem hypothesisPowerGrowth_regHamiltonian_C (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (hypothesisPowerGrowth_regHamiltonian hmon hweak hε hε1).C = regConst d hweak.C hweak.α ε :=
  rfl

/-- The exponent `α` of `hypothesisPowerGrowth_regHamiltonian` is that of (A4). -/
@[simp] theorem hypothesisPowerGrowth_regHamiltonian_α (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (hypothesisPowerGrowth_regHamiltonian hmon hweak hε hε1).α = hweak.α :=
  rfl

/-- The exponent `β` of `hypothesisPowerGrowth_regHamiltonian` is that of (A4). -/
@[simp] theorem hypothesisPowerGrowth_regHamiltonian_β (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (hypothesisPowerGrowth_regHamiltonian hmon hweak hε hε1).β = hweak.β :=
  rfl

end AE

end Papers.FerreiraGomesUcer2025.WeakGrowth
