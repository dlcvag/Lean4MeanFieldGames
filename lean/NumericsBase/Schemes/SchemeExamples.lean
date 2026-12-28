/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import NumericsBase.Schemes.MonotoneSchemes
import NumericsBase.Spec.Schemes.SchemeExamples

/-!
# Monotone Scheme Examples: Upwind and Lax–Friedrichs Type Schemes

This file formalizes the three scheme examples of Section 3.4 (`chapter3-HJ.tex`, lines 895–1039)
of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*:

1. **Example 3.17** (`chapter3-HJ.tex`, lines 895–952): the 1D upwind scheme for `u_t + c u_x = 0`
   (`c ≥ 0`), its convex-combination and monotonicity properties under `c Δt / Δx ≤ 1`, its
   centred-difference plus numerical viscosity identity, and `IsMonotoneScheme` on the 1D
   space–time grid.
2. **Example 3.18** (`example:HJ 1D scheme`, `chapter3-HJ.tex`, lines 960–1001): the 1D
   Lax–Friedrichs type scheme for `u_t + H(u_x) = 0` with `H` `L`-Lipschitz, and monotonicity
   under `(Δt / Δx) / 2 * L ≤ θ ≤ 1 / 2` (weak form of Tran's strict inequality).
3. **Example 3.19** (`example:HJ 2D scheme`, `chapter3-HJ.tex`, lines 1008–1039): the 2D
   Lax–Friedrichs type scheme for `u_t + H(u_x, u_y) = 0` with separate Lipschitz constants
   `Lx, Ly`, and monotonicity under `max ((Δt / Δx) / 2 * Lx) ((Δt / Δy) / 2 * Ly) ≤ θ ≤ 1 / 4`.

## Main declarations

* `upwindUpdate`, `upwind_eq_zero_iff`, `upwindUpdate_convex_weights`, `upwindUpdate_mono`,
  `upwind_eq_centered_sub_viscosity`, `upwindOperator`, `upwindOperator_isMonotoneScheme`
* `laxFriedrichs1DUpdate`, `laxFriedrichs1D_eq_zero_iff`, `laxFriedrichs1DUpdate_mono`,
  `laxFriedrichs1DOperator`, `laxFriedrichs1DOperator_isMonotoneScheme`
* `laxFriedrichs2DUpdate`, `laxFriedrichs2D_eq_zero_iff`, `laxFriedrichs2DUpdate_mono`,
  `laxFriedrichs2DOperator`, `laxFriedrichs2DOperator_isMonotoneScheme`
* `grid1D`, `grid2D`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped NNReal

noncomputable section

namespace NumericsBase.Schemes

/-! ### Space–time grids for 1D and 2D examples

`grid1D`, `grid2D` and the update maps and grid operators of the three examples are in
`NumericsBase.Spec.Schemes.SchemeExamples`. -/

private lemma grid1D_step_mem {Δx Δt : ℕ → ℝ} {k : ℕ}
    {z : EuclideanSpace ℝ (Fin 2)} (hz_grid : z ∈ grid1D Δx Δt k) (hz_pos : 0 < z 1) (s : ℤ) :
    z + EuclideanSpace.single 0 ((s : ℝ) * Δx k) - EuclideanSpace.single 1 (Δt k) ∈
      grid1D Δx Δt k := by
  rcases hz_grid with ⟨j, m, hj, hm⟩
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, Nat.cast_zero, zero_mul] at hm
    linarith
  refine ⟨j + s, m - 1, ?_, ?_⟩
  · simp [hj, EuclideanSpace.single]
    ring
  · have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hm_pos), Nat.cast_one]
    simp [hm, hm1, EuclideanSpace.single]
    ring

private lemma grid2D_step_mem {Δx Δy Δt : ℕ → ℝ} {k : ℕ}
    {z : EuclideanSpace ℝ (Fin 3)} (hz_grid : z ∈ grid2D Δx Δy Δt k) (hz_pos : 0 < z 2)
    (sx sy : ℤ) :
    z + EuclideanSpace.single 0 ((sx : ℝ) * Δx k) + EuclideanSpace.single 1 ((sy : ℝ) * Δy k) -
      EuclideanSpace.single 2 (Δt k) ∈ grid2D Δx Δy Δt k := by
  rcases hz_grid with ⟨j, l, m, hj, hl, hm⟩
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, Nat.cast_zero, zero_mul] at hm
    linarith
  refine ⟨j + sx, l + sy, m - 1, ?_, ?_, ?_⟩
  · simp [hj, EuclideanSpace.single]
    ring
  · simp [hl, EuclideanSpace.single]
    ring
  · have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hm_pos), Nat.cast_one]
    simp [hm, hm1, EuclideanSpace.single]
    ring

/-! ### Example 3.17: 1D upwind scheme for `u_t + c u_x = 0` -/

/-- **Algebraic equivalence of the 1D upwind scheme** (Tran, Example 3.17, `chapter3-HJ.tex`,
lines 925–930). -/
theorem upwind_eq_zero_iff {c Δx Δt uPrev uCurr uNext : ℝ} (hΔt : Δt ≠ 0) :
    (uNext - uCurr) / Δt + c * ((uCurr - uPrev) / Δx) = 0 ↔
      uNext = upwindUpdate c Δx Δt uPrev uCurr := by
  dsimp only [upwindUpdate]
  constructor
  · intro h
    have hmul : ((uNext - uCurr) / Δt + c * ((uCurr - uPrev) / Δx)) * Δt = 0 := by
      rw [h, zero_mul]
    have hsimp : ((uNext - uCurr) / Δt + c * ((uCurr - uPrev) / Δx)) * Δt =
        (uNext - uCurr) + c * (Δt / Δx) * (uCurr - uPrev) := by
      field_simp [hΔt]
    linarith
  · intro h
    rw [h]
    field_simp [hΔt]
    ring

/-- **Convex-combination weights of the 1D upwind scheme** (Tran, Example 3.17,
`eq:transport scheme 2`, `chapter3-HJ.tex`, lines 933–936):
under `c ≥ 0` and `c Δt / Δx ≤ 1`, the coefficients `1 - c Δt / Δx` and `c Δt / Δx` are
nonnegative and sum to `1`. -/
theorem upwindUpdate_convex_weights {c Δx Δt : ℝ}
    (hc : 0 ≤ c) (hΔx : 0 < Δx) (hΔt : 0 < Δt) (hcfl : c * (Δt / Δx) ≤ 1) :
    0 ≤ 1 - c * (Δt / Δx) ∧ 0 ≤ c * (Δt / Δx) ∧
      (1 - c * (Δt / Δx)) + c * (Δt / Δx) = 1 :=
  ⟨sub_nonneg.mpr hcfl, mul_nonneg hc (div_nonneg hΔt.le hΔx.le), by ring⟩

/-- **Monotonicity of the 1D upwind update map** (Tran, Example 3.17, `chapter3-HJ.tex`,
lines 929–936): under `c ≥ 0`, `Δx > 0`, `Δt > 0`, and `c Δt / Δx ≤ 1`, `upwindUpdate` is
nondecreasing in each of its two arguments. -/
theorem upwindUpdate_mono {c Δx Δt uPrev₁ uPrev₂ uCurr₁ uCurr₂ : ℝ}
    (hc : 0 ≤ c) (hΔx : 0 < Δx) (hΔt : 0 < Δt) (hcfl : c * (Δt / Δx) ≤ 1)
    (hPrev : uPrev₁ ≤ uPrev₂) (hCurr : uCurr₁ ≤ uCurr₂) :
    upwindUpdate c Δx Δt uPrev₁ uCurr₁ ≤ upwindUpdate c Δx Δt uPrev₂ uCurr₂ := by
  have ⟨hw1, hw2, _⟩ := upwindUpdate_convex_weights hc hΔx hΔt hcfl
  dsimp only [upwindUpdate]
  exact add_le_add (mul_le_mul_of_nonneg_left hCurr hw1) (mul_le_mul_of_nonneg_left hPrev hw2)

/-- **Centred-difference plus numerical viscosity identity for the upwind scheme**
(Tran, Example 3.17, `chapter3-HJ.tex`, lines 942–949). -/
theorem upwind_eq_centered_sub_viscosity {c Δx Δt uPrev uCurr uRight uNext : ℝ}
    (hΔx : Δx ≠ 0) :
    (uNext - uCurr) / Δt + c * ((uCurr - uPrev) / Δx) =
      (uNext - uCurr) / Δt + c * ((uRight - uPrev) / (2 * Δx)) -
        (c * Δx / 2) * ((uRight - 2 * uCurr + uPrev) / Δx ^ 2) := by
  field_simp [hΔx]
  ring

/-- **Monotonicity of the 1D upwind grid operator** (Tran, Example 3.17, `chapter3-HJ.tex`,
lines 932–936): `upwindOperator` satisfies `IsMonotoneScheme` on `{z | 0 < z 1}`. -/
theorem upwindOperator_isMonotoneScheme {c : ℝ} {Δx Δt : ℕ → ℝ}
    (hc : 0 ≤ c) (hΔx : ∀ k, 0 < Δx k) (hΔt : ∀ k, 0 < Δt k)
    (hcfl : ∀ k, c * (Δt k / Δx k) ≤ 1) :
    IsMonotoneScheme {z : EuclideanSpace ℝ (Fin 2) | 0 < z 1}
      (grid1D Δx Δt) (upwindOperator c Δx Δt) := by
  intro k u v z ⟨hz_grid, hz_pos⟩ huv hle
  dsimp only [upwindOperator]
  have hPrev : v (z + EuclideanSpace.single 0 ((-1 : ℤ) * Δx k) - EuclideanSpace.single 1 (Δt k)) ≤
      u (z + EuclideanSpace.single 0 ((-1 : ℤ) * Δx k) - EuclideanSpace.single 1 (Δt k)) :=
    hle _ (grid1D_step_mem hz_grid hz_pos (-1))
  have hCurr : v (z + EuclideanSpace.single 0 ((0 : ℤ) * Δx k) - EuclideanSpace.single 1 (Δt k)) ≤
      u (z + EuclideanSpace.single 0 ((0 : ℤ) * Δx k) - EuclideanSpace.single 1 (Δt k)) :=
    hle _ (grid1D_step_mem hz_grid hz_pos 0)
  have hup := upwindUpdate_mono hc (hΔx k) (hΔt k) (hcfl k) hPrev hCurr
  rw [huv]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hup (v z)) (hΔt k).le

/-! ### Example 3.18: 1D Lax–Friedrichs type scheme for `u_t + H(u_x) = 0` -/

/-- **Algebraic equivalence of the 1D Lax–Friedrichs type scheme** (Tran, Example 3.18,
`chapter3-HJ.tex`, lines 981–990). -/
theorem laxFriedrichs1D_eq_zero_iff {H : ℝ → ℝ} {Δx Δt θ uLeft uCurr uRight uNext : ℝ}
    (hΔx : Δx ≠ 0) (hΔt : Δt ≠ 0) :
    (uNext - uCurr) / Δt + H ((uRight - uLeft) / (2 * Δx)) -
        (θ / (Δt / Δx)) * ((uRight - 2 * uCurr + uLeft) / Δx) = 0 ↔
      uNext = laxFriedrichs1DUpdate H Δx Δt θ uLeft uCurr uRight := by
  dsimp only [laxFriedrichs1DUpdate]
  constructor
  · intro h
    have hmul : ((uNext - uCurr) / Δt + H ((uRight - uLeft) / (2 * Δx)) -
        (θ / (Δt / Δx)) * ((uRight - 2 * uCurr + uLeft) / Δx)) * Δt = 0 := by
      rw [h, zero_mul]
    have hsimp : ((uNext - uCurr) / Δt + H ((uRight - uLeft) / (2 * Δx)) -
        (θ / (Δt / Δx)) * ((uRight - 2 * uCurr + uLeft) / Δx)) * Δt =
        uNext - ((1 - 2 * θ) * uCurr + θ * (uRight + uLeft) -
          Δt * H ((uRight - uLeft) / (2 * Δx))) := by
      field_simp [hΔx, hΔt]
      ring
    linarith
  · intro h
    rw [h]
    field_simp [hΔx, hΔt]
    ring

/-- **Monotonicity of the 1D Lax–Friedrichs type update map** (Tran, Example 3.18,
`example:HJ 1D scheme`, `eq: HJ 1D scheme 2`, `chapter3-HJ.tex`, lines 991–998):
for `H` `L`-Lipschitz, `Δx > 0`, `Δt > 0`, and `(Δt / Δx) / 2 * L ≤ θ ≤ 1 / 2` (weak form of
Tran's strict inequality), `laxFriedrichs1DUpdate` is nondecreasing in each of its three
arguments. -/
theorem laxFriedrichs1DUpdate_mono {H : ℝ → ℝ} {L : NNReal}
    {Δx Δt θ uLeft₁ uLeft₂ uCurr₁ uCurr₂ uRight₁ uRight₂ : ℝ}
    (hH : LipschitzWith L H) (hΔx : 0 < Δx) (hΔt : 0 < Δt)
    (hθ_lo : ((Δt / Δx) / 2) * (L : ℝ) ≤ θ) (hθ_hi : θ ≤ 1 / 2)
    (hLeft : uLeft₁ ≤ uLeft₂) (hCurr : uCurr₁ ≤ uCurr₂) (hRight : uRight₁ ≤ uRight₂) :
    laxFriedrichs1DUpdate H Δx Δt θ uLeft₁ uCurr₁ uRight₁ ≤
      laxFriedrichs1DUpdate H Δx Δt θ uLeft₂ uCurr₂ uRight₂ := by
  have h1 : laxFriedrichs1DUpdate H Δx Δt θ uLeft₁ uCurr₁ uRight₁ ≤
      laxFriedrichs1DUpdate H Δx Δt θ uLeft₁ uCurr₂ uRight₁ := by
    dsimp only [laxFriedrichs1DUpdate]
    have hcoeff : 0 ≤ 1 - 2 * θ := by linarith
    have hm := mul_le_mul_of_nonneg_left hCurr hcoeff
    linarith
  have h2 : laxFriedrichs1DUpdate H Δx Δt θ uLeft₁ uCurr₂ uRight₁ ≤
      laxFriedrichs1DUpdate H Δx Δt θ uLeft₁ uCurr₂ uRight₂ := by
    dsimp only [laxFriedrichs1DUpdate]
    have hlip := lipschitzWith_iff_dist_le_mul.mp hH
      ((uRight₂ - uLeft₁) / (2 * Δx)) ((uRight₁ - uLeft₁) / (2 * Δx))
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have hdiff_eq : (uRight₂ - uLeft₁) / (2 * Δx) - (uRight₁ - uLeft₁) / (2 * Δx) =
        (uRight₂ - uRight₁) / (2 * Δx) := by ring
    rw [hdiff_eq, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hRight) (by positivity))] at hlip
    have hH_le : H ((uRight₂ - uLeft₁) / (2 * Δx)) - H ((uRight₁ - uLeft₁) / (2 * Δx)) ≤
        (L : ℝ) * ((uRight₂ - uRight₁) / (2 * Δx)) := (abs_le.mp hlip).2
    have hmul : Δt * (H ((uRight₂ - uLeft₁) / (2 * Δx)) - H ((uRight₁ - uLeft₁) / (2 * Δx))) ≤
        ((Δt / Δx) / 2) * (L : ℝ) * (uRight₂ - uRight₁) := by
      have h3 := mul_le_mul_of_nonneg_left hH_le hΔt.le
      have heq : Δt * ((L : ℝ) * ((uRight₂ - uRight₁) / (2 * Δx))) =
          ((Δt / Δx) / 2) * (L : ℝ) * (uRight₂ - uRight₁) := by ring
      linarith
    have hθ_mul : ((Δt / Δx) / 2) * (L : ℝ) * (uRight₂ - uRight₁) ≤ θ * (uRight₂ - uRight₁) :=
      mul_le_mul_of_nonneg_right hθ_lo (sub_nonneg.mpr hRight)
    linarith
  have h3 : laxFriedrichs1DUpdate H Δx Δt θ uLeft₁ uCurr₂ uRight₂ ≤
      laxFriedrichs1DUpdate H Δx Δt θ uLeft₂ uCurr₂ uRight₂ := by
    dsimp only [laxFriedrichs1DUpdate]
    have hlip := lipschitzWith_iff_dist_le_mul.mp hH
      ((uRight₂ - uLeft₂) / (2 * Δx)) ((uRight₂ - uLeft₁) / (2 * Δx))
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have hdiff_eq : (uRight₂ - uLeft₂) / (2 * Δx) - (uRight₂ - uLeft₁) / (2 * Δx) =
        -((uLeft₂ - uLeft₁) / (2 * Δx)) := by ring
    rw [hdiff_eq, abs_neg,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hLeft) (by positivity))] at hlip
    have hH_le : H ((uRight₂ - uLeft₂) / (2 * Δx)) - H ((uRight₂ - uLeft₁) / (2 * Δx)) ≤
        (L : ℝ) * ((uLeft₂ - uLeft₁) / (2 * Δx)) := (abs_le.mp hlip).2
    have hmul : Δt * (H ((uRight₂ - uLeft₂) / (2 * Δx)) - H ((uRight₂ - uLeft₁) / (2 * Δx))) ≤
        ((Δt / Δx) / 2) * (L : ℝ) * (uLeft₂ - uLeft₁) := by
      have h4 := mul_le_mul_of_nonneg_left hH_le hΔt.le
      have heq : Δt * ((L : ℝ) * ((uLeft₂ - uLeft₁) / (2 * Δx))) =
          ((Δt / Δx) / 2) * (L : ℝ) * (uLeft₂ - uLeft₁) := by ring
      linarith
    have hθ_mul : ((Δt / Δx) / 2) * (L : ℝ) * (uLeft₂ - uLeft₁) ≤ θ * (uLeft₂ - uLeft₁) :=
      mul_le_mul_of_nonneg_right hθ_lo (sub_nonneg.mpr hLeft)
    linarith
  exact h1.trans (h2.trans h3)

/-- **Monotonicity of the 1D Lax–Friedrichs grid operator** (Tran, Example 3.18,
`example:HJ 1D scheme`, `chapter3-HJ.tex`, lines 991–998): `laxFriedrichs1DOperator` satisfies
`IsMonotoneScheme` on `{z | 0 < z 1}`. -/
theorem laxFriedrichs1DOperator_isMonotoneScheme {H : ℝ → ℝ} {L : NNReal}
    {Δx Δt : ℕ → ℝ} {θ : ℝ}
    (hH : LipschitzWith L H) (hΔx : ∀ k, 0 < Δx k) (hΔt : ∀ k, 0 < Δt k)
    (hθ_lo : ∀ k, ((Δt k / Δx k) / 2) * (L : ℝ) ≤ θ) (hθ_hi : θ ≤ 1 / 2) :
    IsMonotoneScheme {z : EuclideanSpace ℝ (Fin 2) | 0 < z 1}
      (grid1D Δx Δt) (laxFriedrichs1DOperator H Δx Δt θ) := by
  intro k u v z ⟨hz_grid, hz_pos⟩ huv hle
  dsimp only [laxFriedrichs1DOperator]
  have hLeft := hle _ (grid1D_step_mem hz_grid hz_pos (-1))
  have hCurr := hle _ (grid1D_step_mem hz_grid hz_pos 0)
  have hRight := hle _ (grid1D_step_mem hz_grid hz_pos 1)
  have hup := laxFriedrichs1DUpdate_mono hH (hΔx k) (hΔt k) (hθ_lo k) hθ_hi hLeft hCurr hRight
  rw [huv]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hup (v z)) (hΔt k).le

/-! ### Example 3.19: 2D Lax–Friedrichs type scheme for `u_t + H(u_x, u_y) = 0` -/

/-- **Algebraic equivalence of the 2D Lax–Friedrichs type scheme** (Tran, Example 3.19,
`chapter3-HJ.tex`, lines 1030–1033). -/
theorem laxFriedrichs2D_eq_zero_iff
    {H : ℝ → ℝ → ℝ} {Δx Δy Δt θ uLeft uRight uDown uUp uCurr uNext : ℝ}
    (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0) (hΔt : Δt ≠ 0) :
    (uNext - uCurr) / Δt +
        H ((uRight - uLeft) / (2 * Δx)) ((uUp - uDown) / (2 * Δy)) -
        ((θ / (Δt / Δx)) * ((uRight - 2 * uCurr + uLeft) / Δx) +
         (θ / (Δt / Δy)) * ((uUp - 2 * uCurr + uDown) / Δy)) = 0 ↔
      uNext = laxFriedrichs2DUpdate H Δx Δy Δt θ uLeft uRight uDown uUp uCurr := by
  dsimp only [laxFriedrichs2DUpdate]
  constructor
  · intro h
    have hmul : ((uNext - uCurr) / Δt +
        H ((uRight - uLeft) / (2 * Δx)) ((uUp - uDown) / (2 * Δy)) -
        ((θ / (Δt / Δx)) * ((uRight - 2 * uCurr + uLeft) / Δx) +
         (θ / (Δt / Δy)) * ((uUp - 2 * uCurr + uDown) / Δy))) * Δt = 0 := by
      rw [h, zero_mul]
    have hsimp : ((uNext - uCurr) / Δt +
        H ((uRight - uLeft) / (2 * Δx)) ((uUp - uDown) / (2 * Δy)) -
        ((θ / (Δt / Δx)) * ((uRight - 2 * uCurr + uLeft) / Δx) +
         (θ / (Δt / Δy)) * ((uUp - 2 * uCurr + uDown) / Δy))) * Δt =
        uNext - ((1 - 4 * θ) * uCurr + θ * (uRight + uLeft + uUp + uDown) -
          Δt * H ((uRight - uLeft) / (2 * Δx)) ((uUp - uDown) / (2 * Δy))) := by
      field_simp [hΔx, hΔy, hΔt]
      ring
    linarith
  · intro h
    rw [h]
    field_simp [hΔx, hΔy, hΔt]
    ring

/-- **Monotonicity of the 2D Lax–Friedrichs type update map** (Tran, Example 3.19,
`example:HJ 2D scheme`, `eq: HJ 2D scheme 1`, `chapter3-HJ.tex`, lines 1034–1038):
for `H : ℝ → ℝ → ℝ` `Lx`-Lipschitz in its first variable and `Ly`-Lipschitz in its second,
`Δx, Δy, Δt > 0`, and `((Δt / Δx) / 2) * Lx ≤ θ`, `((Δt / Δy) / 2) * Ly ≤ θ`, `θ ≤ 1 / 4`
(weak form of Tran's strict inequality), `laxFriedrichs2DUpdate` is nondecreasing in each of its
five arguments. -/
theorem laxFriedrichs2DUpdate_mono {H : ℝ → ℝ → ℝ} {Lx Ly : NNReal}
    {Δx Δy Δt θ uLeft₁ uLeft₂ uRight₁ uRight₂ uDown₁ uDown₂ uUp₁ uUp₂ uCurr₁ uCurr₂ : ℝ}
    (hHx : ∀ q, LipschitzWith Lx (fun p => H p q))
    (hHy : ∀ p, LipschitzWith Ly (fun q => H p q))
    (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hΔt : 0 < Δt)
    (hθ_x : ((Δt / Δx) / 2) * (Lx : ℝ) ≤ θ)
    (hθ_y : ((Δt / Δy) / 2) * (Ly : ℝ) ≤ θ)
    (hθ_hi : θ ≤ 1 / 4)
    (hLeft : uLeft₁ ≤ uLeft₂) (hRight : uRight₁ ≤ uRight₂)
    (hDown : uDown₁ ≤ uDown₂) (hUp : uUp₁ ≤ uUp₂) (hCurr : uCurr₁ ≤ uCurr₂) :
    laxFriedrichs2DUpdate H Δx Δy Δt θ uLeft₁ uRight₁ uDown₁ uUp₁ uCurr₁ ≤
      laxFriedrichs2DUpdate H Δx Δy Δt θ uLeft₂ uRight₂ uDown₂ uUp₂ uCurr₂ := by
  have h1 : laxFriedrichs2DUpdate H Δx Δy Δt θ uLeft₁ uRight₁ uDown₁ uUp₁ uCurr₁ ≤
      laxFriedrichs2DUpdate H Δx Δy Δt θ uLeft₁ uRight₁ uDown₁ uUp₁ uCurr₂ := by
    dsimp only [laxFriedrichs2DUpdate]
    have hcoeff : 0 ≤ 1 - 4 * θ := by linarith
    have hm := mul_le_mul_of_nonneg_left hCurr hcoeff
    linarith
  have h2 : laxFriedrichs2DUpdate H Δx Δy Δt θ uLeft₁ uRight₁ uDown₁ uUp₁ uCurr₂ ≤
      laxFriedrichs2DUpdate H Δx Δy Δt θ uLeft₁ uRight₂ uDown₁ uUp₁ uCurr₂ := by
    dsimp only [laxFriedrichs2DUpdate]
    have hlip := lipschitzWith_iff_dist_le_mul.mp (hHx ((uUp₁ - uDown₁) / (2 * Δy)))
      ((uRight₂ - uLeft₁) / (2 * Δx)) ((uRight₁ - uLeft₁) / (2 * Δx))
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have hdiff_eq : (uRight₂ - uLeft₁) / (2 * Δx) - (uRight₁ - uLeft₁) / (2 * Δx) =
        (uRight₂ - uRight₁) / (2 * Δx) := by ring
    rw [hdiff_eq, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hRight) (by positivity))] at hlip
    have hH_le : H ((uRight₂ - uLeft₁) / (2 * Δx)) ((uUp₁ - uDown₁) / (2 * Δy)) -
        H ((uRight₁ - uLeft₁) / (2 * Δx)) ((uUp₁ - uDown₁) / (2 * Δy)) ≤
        (Lx : ℝ) * ((uRight₂ - uRight₁) / (2 * Δx)) := (abs_le.mp hlip).2
    have hmul : Δt * (H ((uRight₂ - uLeft₁) / (2 * Δx)) ((uUp₁ - uDown₁) / (2 * Δy)) -
        H ((uRight₁ - uLeft₁) / (2 * Δx)) ((uUp₁ - uDown₁) / (2 * Δy))) ≤
        ((Δt / Δx) / 2) * (Lx : ℝ) * (uRight₂ - uRight₁) := by
      have hm := mul_le_mul_of_nonneg_left hH_le hΔt.le
      have heq : Δt * ((Lx : ℝ) * ((uRight₂ - uRight₁) / (2 * Δx))) =
          ((Δt / Δx) / 2) * (Lx : ℝ) * (uRight₂ - uRight₁) := by ring
      linarith
    have hθ_mul : ((Δt / Δx) / 2) * (Lx : ℝ) * (uRight₂ - uRight₁) ≤ θ * (uRight₂ - uRight₁) :=
      mul_le_mul_of_nonneg_right hθ_x (sub_nonneg.mpr hRight)
    linarith
  have h3 : laxFriedrichs2DUpdate H Δx Δy Δt θ uLeft₁ uRight₂ uDown₁ uUp₁ uCurr₂ ≤
      laxFriedrichs2DUpdate H Δx Δy Δt θ uLeft₂ uRight₂ uDown₁ uUp₁ uCurr₂ := by
    dsimp only [laxFriedrichs2DUpdate]
    have hlip := lipschitzWith_iff_dist_le_mul.mp (hHx ((uUp₁ - uDown₁) / (2 * Δy)))
      ((uRight₂ - uLeft₂) / (2 * Δx)) ((uRight₂ - uLeft₁) / (2 * Δx))
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have hdiff_eq : (uRight₂ - uLeft₂) / (2 * Δx) - (uRight₂ - uLeft₁) / (2 * Δx) =
        -((uLeft₂ - uLeft₁) / (2 * Δx)) := by ring
    rw [hdiff_eq, abs_neg,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hLeft) (by positivity))] at hlip
    have hH_le : H ((uRight₂ - uLeft₂) / (2 * Δx)) ((uUp₁ - uDown₁) / (2 * Δy)) -
        H ((uRight₂ - uLeft₁) / (2 * Δx)) ((uUp₁ - uDown₁) / (2 * Δy)) ≤
        (Lx : ℝ) * ((uLeft₂ - uLeft₁) / (2 * Δx)) := (abs_le.mp hlip).2
    have hmul : Δt * (H ((uRight₂ - uLeft₂) / (2 * Δx)) ((uUp₁ - uDown₁) / (2 * Δy)) -
        H ((uRight₂ - uLeft₁) / (2 * Δx)) ((uUp₁ - uDown₁) / (2 * Δy))) ≤
        ((Δt / Δx) / 2) * (Lx : ℝ) * (uLeft₂ - uLeft₁) := by
      have hm := mul_le_mul_of_nonneg_left hH_le hΔt.le
      have heq : Δt * ((Lx : ℝ) * ((uLeft₂ - uLeft₁) / (2 * Δx))) =
          ((Δt / Δx) / 2) * (Lx : ℝ) * (uLeft₂ - uLeft₁) := by ring
      linarith
    have hθ_mul : ((Δt / Δx) / 2) * (Lx : ℝ) * (uLeft₂ - uLeft₁) ≤ θ * (uLeft₂ - uLeft₁) :=
      mul_le_mul_of_nonneg_right hθ_x (sub_nonneg.mpr hLeft)
    linarith
  have h4 : laxFriedrichs2DUpdate H Δx Δy Δt θ uLeft₂ uRight₂ uDown₁ uUp₁ uCurr₂ ≤
      laxFriedrichs2DUpdate H Δx Δy Δt θ uLeft₂ uRight₂ uDown₁ uUp₂ uCurr₂ := by
    dsimp only [laxFriedrichs2DUpdate]
    have hlip := lipschitzWith_iff_dist_le_mul.mp (hHy ((uRight₂ - uLeft₂) / (2 * Δx)))
      ((uUp₂ - uDown₁) / (2 * Δy)) ((uUp₁ - uDown₁) / (2 * Δy))
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have hdiff_eq : (uUp₂ - uDown₁) / (2 * Δy) - (uUp₁ - uDown₁) / (2 * Δy) =
        (uUp₂ - uUp₁) / (2 * Δy) := by ring
    rw [hdiff_eq, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hUp) (by positivity))] at hlip
    have hH_le : H ((uRight₂ - uLeft₂) / (2 * Δx)) ((uUp₂ - uDown₁) / (2 * Δy)) -
        H ((uRight₂ - uLeft₂) / (2 * Δx)) ((uUp₁ - uDown₁) / (2 * Δy)) ≤
        (Ly : ℝ) * ((uUp₂ - uUp₁) / (2 * Δy)) := (abs_le.mp hlip).2
    have hmul : Δt * (H ((uRight₂ - uLeft₂) / (2 * Δx)) ((uUp₂ - uDown₁) / (2 * Δy)) -
        H ((uRight₂ - uLeft₂) / (2 * Δx)) ((uUp₁ - uDown₁) / (2 * Δy))) ≤
        ((Δt / Δy) / 2) * (Ly : ℝ) * (uUp₂ - uUp₁) := by
      have hm := mul_le_mul_of_nonneg_left hH_le hΔt.le
      have heq : Δt * ((Ly : ℝ) * ((uUp₂ - uUp₁) / (2 * Δy))) =
          ((Δt / Δy) / 2) * (Ly : ℝ) * (uUp₂ - uUp₁) := by ring
      linarith
    have hθ_mul : ((Δt / Δy) / 2) * (Ly : ℝ) * (uUp₂ - uUp₁) ≤ θ * (uUp₂ - uUp₁) :=
      mul_le_mul_of_nonneg_right hθ_y (sub_nonneg.mpr hUp)
    linarith
  have h5 : laxFriedrichs2DUpdate H Δx Δy Δt θ uLeft₂ uRight₂ uDown₁ uUp₂ uCurr₂ ≤
      laxFriedrichs2DUpdate H Δx Δy Δt θ uLeft₂ uRight₂ uDown₂ uUp₂ uCurr₂ := by
    dsimp only [laxFriedrichs2DUpdate]
    have hlip := lipschitzWith_iff_dist_le_mul.mp (hHy ((uRight₂ - uLeft₂) / (2 * Δx)))
      ((uUp₂ - uDown₂) / (2 * Δy)) ((uUp₂ - uDown₁) / (2 * Δy))
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have hdiff_eq : (uUp₂ - uDown₂) / (2 * Δy) - (uUp₂ - uDown₁) / (2 * Δy) =
        -((uDown₂ - uDown₁) / (2 * Δy)) := by ring
    rw [hdiff_eq, abs_neg,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hDown) (by positivity))] at hlip
    have hH_le : H ((uRight₂ - uLeft₂) / (2 * Δx)) ((uUp₂ - uDown₂) / (2 * Δy)) -
        H ((uRight₂ - uLeft₂) / (2 * Δx)) ((uUp₂ - uDown₁) / (2 * Δy)) ≤
        (Ly : ℝ) * ((uDown₂ - uDown₁) / (2 * Δy)) := (abs_le.mp hlip).2
    have hmul : Δt * (H ((uRight₂ - uLeft₂) / (2 * Δx)) ((uUp₂ - uDown₂) / (2 * Δy)) -
        H ((uRight₂ - uLeft₂) / (2 * Δx)) ((uUp₂ - uDown₁) / (2 * Δy))) ≤
        ((Δt / Δy) / 2) * (Ly : ℝ) * (uDown₂ - uDown₁) := by
      have hm := mul_le_mul_of_nonneg_left hH_le hΔt.le
      have heq : Δt * ((Ly : ℝ) * ((uDown₂ - uDown₁) / (2 * Δy))) =
          ((Δt / Δy) / 2) * (Ly : ℝ) * (uDown₂ - uDown₁) := by ring
      linarith
    have hθ_mul : ((Δt / Δy) / 2) * (Ly : ℝ) * (uDown₂ - uDown₁) ≤ θ * (uDown₂ - uDown₁) :=
      mul_le_mul_of_nonneg_right hθ_y (sub_nonneg.mpr hDown)
    linarith
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- **Monotonicity of the 2D Lax–Friedrichs grid operator** (Tran, Example 3.19,
`example:HJ 2D scheme`, `chapter3-HJ.tex`, lines 1034–1038): `laxFriedrichs2DOperator` satisfies
`IsMonotoneScheme` on `{z | 0 < z 2}`. -/
theorem laxFriedrichs2DOperator_isMonotoneScheme {H : ℝ → ℝ → ℝ} {Lx Ly : NNReal}
    {Δx Δy Δt : ℕ → ℝ} {θ : ℝ}
    (hHx : ∀ q, LipschitzWith Lx (fun p => H p q))
    (hHy : ∀ p, LipschitzWith Ly (fun q => H p q))
    (hΔx : ∀ k, 0 < Δx k) (hΔy : ∀ k, 0 < Δy k) (hΔt : ∀ k, 0 < Δt k)
    (hθ_x : ∀ k, ((Δt k / Δx k) / 2) * (Lx : ℝ) ≤ θ)
    (hθ_y : ∀ k, ((Δt k / Δy k) / 2) * (Ly : ℝ) ≤ θ)
    (hθ_hi : θ ≤ 1 / 4) :
    IsMonotoneScheme {z : EuclideanSpace ℝ (Fin 3) | 0 < z 2}
      (grid2D Δx Δy Δt) (laxFriedrichs2DOperator H Δx Δy Δt θ) := by
  intro k u v z ⟨hz_grid, hz_pos⟩ huv hle
  dsimp only [laxFriedrichs2DOperator]
  have hLeft := hle _ (grid2D_step_mem hz_grid hz_pos (-1) 0)
  have hRight := hle _ (grid2D_step_mem hz_grid hz_pos 1 0)
  have hDown := hle _ (grid2D_step_mem hz_grid hz_pos 0 (-1))
  have hUp := hle _ (grid2D_step_mem hz_grid hz_pos 0 1)
  have hCurr := hle _ (grid2D_step_mem hz_grid hz_pos 0 0)
  have hup := laxFriedrichs2DUpdate_mono hHx hHy (hΔx k) (hΔy k) (hΔt k)
    (hθ_x k) (hθ_y k) hθ_hi hLeft hRight hDown hUp hCurr
  rw [huv]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hup (v z)) (hΔt k).le

end NumericsBase.Schemes

end
