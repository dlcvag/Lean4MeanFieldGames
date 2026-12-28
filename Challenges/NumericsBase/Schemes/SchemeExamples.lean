/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import NumericsBase.Spec.Schemes.MonotoneSchemes
import NumericsBase.Spec.Schemes.SchemeExamples

/-!
# Challenge: monotonicity of the upwind and Lax–Friedrichs type schemes

Targets from `NumericsBase.Schemes.SchemeExamples`, for Examples 3.17–3.19 (`chapter3-HJ.tex`, lines
895–1039) of Hung V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications*. Each statement is the
proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped NNReal

noncomputable section

namespace NumericsBase.Schemes

/-- **Algebraic equivalence of the 1D upwind scheme** (Tran, Example 3.17, `chapter3-HJ.tex`,
lines 925–930). -/
theorem upwind_eq_zero_iff {c Δx Δt uPrev uCurr uNext : ℝ} (hΔt : Δt ≠ 0) :
    (uNext - uCurr) / Δt + c * ((uCurr - uPrev) / Δx) = 0 ↔
      uNext = upwindUpdate c Δx Δt uPrev uCurr := by
  sorry

/-- **Convex-combination weights of the 1D upwind scheme** (Tran, Example 3.17,
`eq:transport scheme 2`, `chapter3-HJ.tex`, lines 933–936):
under `c ≥ 0` and `c Δt / Δx ≤ 1`, the coefficients `1 - c Δt / Δx` and `c Δt / Δx` are
nonnegative and sum to `1`. -/
theorem upwindUpdate_convex_weights {c Δx Δt : ℝ}
    (hc : 0 ≤ c) (hΔx : 0 < Δx) (hΔt : 0 < Δt) (hcfl : c * (Δt / Δx) ≤ 1) :
    0 ≤ 1 - c * (Δt / Δx) ∧ 0 ≤ c * (Δt / Δx) ∧
      (1 - c * (Δt / Δx)) + c * (Δt / Δx) = 1 := by
  sorry

/-- **Monotonicity of the 1D upwind update map** (Tran, Example 3.17, `chapter3-HJ.tex`,
lines 929–936): under `c ≥ 0`, `Δx > 0`, `Δt > 0`, and `c Δt / Δx ≤ 1`, `upwindUpdate` is
nondecreasing in each of its two arguments. -/
theorem upwindUpdate_mono {c Δx Δt uPrev₁ uPrev₂ uCurr₁ uCurr₂ : ℝ}
    (hc : 0 ≤ c) (hΔx : 0 < Δx) (hΔt : 0 < Δt) (hcfl : c * (Δt / Δx) ≤ 1)
    (hPrev : uPrev₁ ≤ uPrev₂) (hCurr : uCurr₁ ≤ uCurr₂) :
    upwindUpdate c Δx Δt uPrev₁ uCurr₁ ≤ upwindUpdate c Δx Δt uPrev₂ uCurr₂ := by
  sorry

/-- **Centred-difference plus numerical viscosity identity for the upwind scheme**
(Tran, Example 3.17, `chapter3-HJ.tex`, lines 942–949). -/
theorem upwind_eq_centered_sub_viscosity {c Δx Δt uPrev uCurr uRight uNext : ℝ}
    (hΔx : Δx ≠ 0) :
    (uNext - uCurr) / Δt + c * ((uCurr - uPrev) / Δx) =
      (uNext - uCurr) / Δt + c * ((uRight - uPrev) / (2 * Δx)) -
        (c * Δx / 2) * ((uRight - 2 * uCurr + uPrev) / Δx ^ 2) := by
  sorry

/-- **Monotonicity of the 1D upwind grid operator** (Tran, Example 3.17, `chapter3-HJ.tex`,
lines 932–936): `upwindOperator` satisfies `IsMonotoneScheme` on `{z | 0 < z 1}`. -/
theorem upwindOperator_isMonotoneScheme {c : ℝ} {Δx Δt : ℕ → ℝ}
    (hc : 0 ≤ c) (hΔx : ∀ k, 0 < Δx k) (hΔt : ∀ k, 0 < Δt k)
    (hcfl : ∀ k, c * (Δt k / Δx k) ≤ 1) :
    IsMonotoneScheme {z : EuclideanSpace ℝ (Fin 2) | 0 < z 1}
      (grid1D Δx Δt) (upwindOperator c Δx Δt) := by
  sorry

/-- **Algebraic equivalence of the 1D Lax–Friedrichs type scheme** (Tran, Example 3.18,
`chapter3-HJ.tex`, lines 981–990). -/
theorem laxFriedrichs1D_eq_zero_iff {H : ℝ → ℝ} {Δx Δt θ uLeft uCurr uRight uNext : ℝ}
    (hΔx : Δx ≠ 0) (hΔt : Δt ≠ 0) :
    (uNext - uCurr) / Δt + H ((uRight - uLeft) / (2 * Δx)) -
        (θ / (Δt / Δx)) * ((uRight - 2 * uCurr + uLeft) / Δx) = 0 ↔
      uNext = laxFriedrichs1DUpdate H Δx Δt θ uLeft uCurr uRight := by
  sorry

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
  sorry

/-- **Monotonicity of the 1D Lax–Friedrichs grid operator** (Tran, Example 3.18,
`example:HJ 1D scheme`, `chapter3-HJ.tex`, lines 991–998): `laxFriedrichs1DOperator` satisfies
`IsMonotoneScheme` on `{z | 0 < z 1}`. -/
theorem laxFriedrichs1DOperator_isMonotoneScheme {H : ℝ → ℝ} {L : NNReal}
    {Δx Δt : ℕ → ℝ} {θ : ℝ}
    (hH : LipschitzWith L H) (hΔx : ∀ k, 0 < Δx k) (hΔt : ∀ k, 0 < Δt k)
    (hθ_lo : ∀ k, ((Δt k / Δx k) / 2) * (L : ℝ) ≤ θ) (hθ_hi : θ ≤ 1 / 2) :
    IsMonotoneScheme {z : EuclideanSpace ℝ (Fin 2) | 0 < z 1}
      (grid1D Δx Δt) (laxFriedrichs1DOperator H Δx Δt θ) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end NumericsBase.Schemes

end
