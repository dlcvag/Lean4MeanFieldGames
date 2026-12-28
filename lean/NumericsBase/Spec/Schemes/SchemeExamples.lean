/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: the upwind and Lax–Friedrichs type schemes

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Examples 3.17–3.19 (`chapter3-HJ.tex`, lines
895–1039). The definitions were
moved here unchanged from `NumericsBase.Schemes.SchemeExamples` on 10 December 2026
(`docs/SPEC_CHANGES.md`).

## Main definitions

* `NumericsBase.Schemes.grid1D`, `NumericsBase.Schemes.grid2D`: the space–time grids.
* `NumericsBase.Schemes.upwindUpdate`, `NumericsBase.Schemes.upwindOperator`: Example 3.17.
* `NumericsBase.Schemes.laxFriedrichs1DUpdate`, `NumericsBase.Schemes.laxFriedrichs1DOperator`:
  Example 3.18.
* `NumericsBase.Schemes.laxFriedrichs2DUpdate`, `NumericsBase.Schemes.laxFriedrichs2DOperator`:
  Example 3.19.
-/

set_option autoImplicit false


noncomputable section

namespace NumericsBase.Schemes

/-- Uniform 1D space–time grid `X_k = {(j Δx_k, m Δt_k) : j ∈ ℤ, m ∈ ℕ}` embedded in
`EuclideanSpace ℝ (Fin 2)` (coordinate `0` is space, coordinate `1` is time;
Tran, `chapter3-HJ.tex`, lines 911 and 974). -/
def grid1D (Δx Δt : ℕ → ℝ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∃ (j : ℤ) (m : ℕ), z 0 = (j : ℝ) * Δx k ∧ z 1 = (m : ℝ) * Δt k}

/-- Uniform 2D space–time grid `X_k = {(j Δx_k, l Δy_k, m Δt_k) : j, l ∈ ℤ, m ∈ ℕ}` embedded in
`EuclideanSpace ℝ (Fin 3)` (coordinates `0, 1` are space, coordinate `2` is time;
Tran, `chapter3-HJ.tex`, line 1024). -/
def grid2D (Δx Δy Δt : ℕ → ℝ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {z | ∃ (j l : ℤ) (m : ℕ),
    z 0 = (j : ℝ) * Δx k ∧ z 1 = (l : ℝ) * Δy k ∧ z 2 = (m : ℝ) * Δt k}

/-- **One-step update map of the 1D upwind scheme** (Tran, Example 3.17, `eq:transport scheme 1`,
`chapter3-HJ.tex`, lines 929–931):
`U_j^{n+1} = (1 - c Δt / Δx) U_j^n + (c Δt / Δx) U_{j-1}^n`. -/
def upwindUpdate (c Δx Δt : ℝ) (uPrev uCurr : ℝ) : ℝ :=
  (1 - c * (Δt / Δx)) * uCurr + c * (Δt / Δx) * uPrev

/-- **Grid operator `M_k` for the 1D upwind scheme** (Tran, Example 3.17, `chapter3-HJ.tex`,
lines 923–931). -/
def upwindOperator (c : ℝ) (Δx Δt : ℕ → ℝ) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (u z - upwindUpdate c (Δx k) (Δt k)
    (u (z + EuclideanSpace.single 0 ((-1 : ℤ) * Δx k) - EuclideanSpace.single 1 (Δt k)))
    (u (z + EuclideanSpace.single 0 ((0 : ℤ) * Δx k) - EuclideanSpace.single 1 (Δt k)))) / Δt k

/-- **One-step update map of the 1D Lax–Friedrichs type scheme** (Tran, Example 3.18,
`eq: HJ 1D scheme 1`, `chapter3-HJ.tex`, lines 987–990):
`U_j^{n+1} = (1 - 2θ) U_j^n + θ (U_{j+1}^n + U_{j-1}^n)`
`- Δt H((U_{j+1}^n - U_{j-1}^n) / (2 Δx))`. -/
def laxFriedrichs1DUpdate (H : ℝ → ℝ) (Δx Δt θ : ℝ) (uLeft uCurr uRight : ℝ) : ℝ :=
  (1 - 2 * θ) * uCurr + θ * (uRight + uLeft) - Δt * H ((uRight - uLeft) / (2 * Δx))

/-- **Grid operator `M_k` for the 1D Lax–Friedrichs type scheme** (Tran, Example 3.18,
`chapter3-HJ.tex`, lines 981–990). -/
def laxFriedrichs1DOperator (H : ℝ → ℝ) (Δx Δt : ℕ → ℝ) (θ : ℝ) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (u z - laxFriedrichs1DUpdate H (Δx k) (Δt k) θ
    (u (z + EuclideanSpace.single 0 ((-1 : ℤ) * Δx k) - EuclideanSpace.single 1 (Δt k)))
    (u (z + EuclideanSpace.single 0 ((0 : ℤ) * Δx k) - EuclideanSpace.single 1 (Δt k)))
    (u (z + EuclideanSpace.single 0 ((1 : ℤ) * Δx k) - EuclideanSpace.single 1 (Δt k)))) / Δt k

/-- **One-step update map of the 2D Lax–Friedrichs type scheme** (Tran, Example 3.19,
`example:HJ 2D scheme`, `chapter3-HJ.tex`, lines 1030–1033):
`U_{j,l}^{n+1} = (1 - 4θ) U_{j,l}^n + θ (U_{j+1,l}^n + U_{j-1,l}^n + U_{j,l+1}^n + U_{j,l-1}^n) -
Δt H((U_{j+1,l}^n - U_{j-1,l}^n) / (2 Δx), (U_{j,l+1}^n - U_{j,l-1}^n) / (2 Δy))`. -/
def laxFriedrichs2DUpdate (H : ℝ → ℝ → ℝ) (Δx Δy Δt θ : ℝ)
    (uLeft uRight uDown uUp uCurr : ℝ) : ℝ :=
  (1 - 4 * θ) * uCurr + θ * (uRight + uLeft + uUp + uDown) -
    Δt * H ((uRight - uLeft) / (2 * Δx)) ((uUp - uDown) / (2 * Δy))

/-- **Grid operator `M_k` for the 2D Lax–Friedrichs type scheme** (Tran, Example 3.19,
`chapter3-HJ.tex`, lines 1030–1033). -/
def laxFriedrichs2DOperator (H : ℝ → ℝ → ℝ) (Δx Δy Δt : ℕ → ℝ) (θ : ℝ) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (u z - laxFriedrichs2DUpdate H (Δx k) (Δy k) (Δt k) θ
    (u (z + EuclideanSpace.single 0 ((-1 : ℤ) * Δx k) + EuclideanSpace.single 1 ((0 : ℤ) * Δy k) -
      EuclideanSpace.single 2 (Δt k)))
    (u (z + EuclideanSpace.single 0 ((1 : ℤ) * Δx k) + EuclideanSpace.single 1 ((0 : ℤ) * Δy k) -
      EuclideanSpace.single 2 (Δt k)))
    (u (z + EuclideanSpace.single 0 ((0 : ℤ) * Δx k) + EuclideanSpace.single 1 ((-1 : ℤ) * Δy k) -
      EuclideanSpace.single 2 (Δt k)))
    (u (z + EuclideanSpace.single 0 ((0 : ℤ) * Δx k) + EuclideanSpace.single 1 ((1 : ℤ) * Δy k) -
      EuclideanSpace.single 2 (Δt k)))
    (u (z + EuclideanSpace.single 0 ((0 : ℤ) * Δx k) + EuclideanSpace.single 1 ((0 : ℤ) * Δy k) -
      EuclideanSpace.single 2 (Δt k)))) / Δt k

end NumericsBase.Schemes

end
