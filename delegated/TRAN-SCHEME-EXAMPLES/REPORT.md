# Report: TRAN-SCHEME-EXAMPLES

## Summary

Formalized Examples 3.17, 3.18 (`example:HJ 1D scheme`), and 3.19 (`example:HJ 2D scheme`) of
Section 3.4 (`chapter3-HJ.tex`, lines 895–1039) of Hung V. Tran, *Hamilton–Jacobi Equations:
Theory and Applications*: the 1D upwind scheme and the 1D and 2D Lax–Friedrichs type schemes,
their algebraic rewrites, monotonicity of their one-step update maps under the weak mesh
conditions, the upwind numerical-viscosity identity, and `IsMonotoneScheme` on the space–time
grids.

Files written:
- `lean/NumericsBase/Schemes/SchemeExamples.lean`
- `docs/proposals/TRAN-SCHEME-EXAMPLES.md`
- `delegated/TRAN-SCHEME-EXAMPLES/REPORT.md`

## What was stated and proved

All declarations live in `NumericsBase.Schemes` (`lean/NumericsBase/Schemes/SchemeExamples.lean`):

1. **Grids**: `grid1D`, `grid2D`.
2. **Example 3.17 (1D upwind scheme, lines 895–952)**:
   - `upwindUpdate`: one-step update `(1 - c Δt / Δx) uCurr + (c Δt / Δx) uPrev`.
   - `upwind_eq_zero_iff`: equivalence with `(uNext - uCurr) / Δt + c (uCurr - uPrev) / Δx = 0`.
   - `upwindUpdate_convex_weights`: nonnegative weights summing to `1` under `0 ≤ c` and
     `c Δt / Δx ≤ 1`.
   - `upwindUpdate_mono`: monotonicity in both old values under `0 ≤ c` and `c Δt / Δx ≤ 1`.
   - `upwind_eq_centered_sub_viscosity`: centred-difference plus numerical-viscosity identity
     (lines 942–949).
   - `upwindOperator`, `upwindOperator_isMonotoneScheme`: `IsMonotoneScheme` on `{z | 0 < z 1}`.
3. **Example 3.18 (1D Lax–Friedrichs type scheme, lines 960–1001)**:
   - `laxFriedrichs1DUpdate`: one-step update `(1 - 2θ) uCurr + θ (uRight + uLeft) - Δt H(...)`.
   - `laxFriedrichs1D_eq_zero_iff`: equivalence with the finite-difference equation (line 981).
   - `laxFriedrichs1DUpdate_mono`: monotonicity in all three old values for `LipschitzWith L H`
     under `(Δt / Δx) / 2 * L ≤ θ ≤ 1 / 2`.
   - `laxFriedrichs1DOperator`, `laxFriedrichs1DOperator_isMonotoneScheme`: `IsMonotoneScheme` on
     `{z | 0 < z 1}`.
4. **Example 3.19 (2D Lax–Friedrichs type scheme, lines 1008–1039)**:
   - `laxFriedrichs2DUpdate`: five-point one-step update.
   - `laxFriedrichs2D_eq_zero_iff`: equivalence with the 2D finite-difference equation (lines
     1030–1033).
   - `laxFriedrichs2DUpdate_mono`: monotonicity in all five old values for `H` with separate
     Lipschitz constants `Lx, Ly` under `((Δt / Δx) / 2) * Lx ≤ θ`, `((Δt / Δy) / 2) * Ly ≤ θ`,
     `θ ≤ 1 / 4`.
   - `laxFriedrichs2DOperator`, `laxFriedrichs2DOperator_isMonotoneScheme`: `IsMonotoneScheme` on
     `{z | 0 < z 2}`.

## What Mathlib or the library already had

- Generalized approximation scheme definitions including `IsMonotoneScheme`:
  `NumericsBase.Schemes.MonotoneSchemes`.
- Lipschitz estimates: Mathlib's `LipschitzWith` (`lipschitzWith_iff_dist_le_mul`).

## What is left and why

Nothing is left out: all three examples are proved without `sorry`. Locality, consistency, and
convergence were not requested by `TASK.md`.

## New definitions needing owner approval

All in `lean/NumericsBase/Schemes/SchemeExamples.lean`, namespace `NumericsBase.Schemes`:
- `grid1D`, `grid2D`
- `upwindUpdate`, `upwindOperator`
- `laxFriedrichs1DUpdate`, `laxFriedrichs1DOperator`
- `laxFriedrichs2DUpdate`, `laxFriedrichs2DOperator`

## Faithfulness to the book's proof

Each example follows Tran (`chapter3-HJ.tex`, lines 895–1039) directly:
- As instructed in `TASK.md`, `‖H'‖_{L^∞}` is formalized via `LipschitzWith L H` (and separate
  `Lx, Ly` in 2D), and the strict mesh inequalities in (3.35) and (3.37) are weakened to `≤`,
  under which monotonicity still holds.
- For the grid operator form (`IsMonotoneScheme`), `M_k u z = (u z - G(u_old)) / Δt k` matches
  the touching-from-above sign convention in `MonotoneSchemes.lean` (`u z = v z` and `v ≤ u` on
  `X_k` imply `M_k u z ≤ M_k v z`).

## Misprints and open questions

- No new misprints beyond the already-recorded duplicate LaTeX label `HJ 1D scheme` in Examples
  3.18 and 3.19 (row 9 of `paper_registry/misprints/Tran2021.md`).

## Verification

- `lake build NumericsBase.Schemes.SchemeExamples check_axioms`: passed.
- `lake exe check_axioms NumericsBase.Schemes.SchemeExamples`: `check_axioms: OK (117 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (23397 declarations in 1055 modules)`,
  `check_axioms: OK (18684 declarations)`, `coherence: 986 notes, 0 problems`).
