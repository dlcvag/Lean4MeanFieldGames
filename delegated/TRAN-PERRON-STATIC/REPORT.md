# Report: TRAN-PERRON-STATIC

## Summary

Formalized Theorem 1.30 (Perron's method for the static Hamilton–Jacobi equation
`u + H(x, Du) = 0` on `ℝⁿ`) from Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter1-HJ.tex`, lines 1519–1527 (proof lines 1530–1579), under the coercivity
assumption `\eqref{con:H-coercive}` (`lines 1506–1517`).

Files written:
- `lean/PDEBase/HamiltonJacobi/PerronStatic.lean`
- `docs/proposals/TRAN-PERRON-STATIC.md`
- `delegated/TRAN-PERRON-STATIC/REPORT.md`

## What was stated and proved

All declarations live in `PDEBase.HamiltonJacobi` (`lean/PDEBase/HamiltonJacobi/PerronStatic.lean`):

1. `perronStaticSubsolutions`: admissible family of functions `v : ℝⁿ → ℝ` with `-C₀ ≤ v ≤ C₀`,
   `LipschitzWith C₁ v`, and `IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) v`.
2. `perronStaticSupremum`: pointwise supremum `sSup ((fun v => v x) '' perronStaticSubsolutions H C₀ C₁)`.
3. `perronStaticSupremum_isStaticViscositySolution` (Theorem 1.30, explicit constants `C₀`, `C₁`):
   under `IsCoerciveStaticHamiltonian H`, for any `C₀` with `∀ x, |H x 0| ≤ C₀` and any
   `C₁ : ℝ≥0` with `∀ x p, H x p ≤ C₀ + 1 → ‖p‖ ≤ C₁`, `u = perronStaticSupremum H C₀ C₁`
   satisfies `-C₀ ≤ u x ≤ C₀`, `LipschitzWith C₁ u`, and
   `IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u`.
4. `exists_lipschitz_staticViscositySolution_perron` (Theorem 1.30, canonical `C₀ = ⨆ y, |H y 0|`):
   obtains `C₁ : ℝ≥0` from `IsCoerciveStaticHamiltonian.exists_norm_le_of_le` on `C₀ + 1` and
   applies `perronStaticSupremum_isStaticViscositySolution`.

## What Mathlib or the library already had

- Static viscosity definitions and `C¹` consistency: `PDEBase.HamiltonJacobi.StaticViscosity`.
- Equivalence with globally `C¹` test functions and strict local minima:
  `PDEBase.HamiltonJacobi.StaticViscosityTest` (`isStaticViscositySupersolution_iff_contDiff`,
  `isStaticViscositySupersolution_iff_contDiff_strictLocalMin`).
- Maximum of two subsolutions and supremum of a family of subsolutions (Lemma 1.29):
  `PDEBase.HamiltonJacobi.StaticSupremum` (`isStaticViscositySubsolution_max`,
  `isStaticViscositySubsolution_sSup`).
- Coercivity assumption `\eqref{con:H-coercive}` and sublevel momentum bound:
  `PDEBase.HamiltonJacobi.StaticLipschitz` (`IsCoerciveStaticHamiltonian`,
  `IsCoerciveStaticHamiltonian.exists_norm_le_of_le`).
- `C¹` gradient bound implies `LipschitzOnWith` on a convex set: Mathlib's
  `Convex.lipschitzOnWith_of_nnnorm_fderiv_le`.

## What is left and why

- Theorem 1.31 (`thm: Perron's method for static equation new`, `chapter1-HJ.tex`, lines 1591–1595),
  uniqueness among Lipschitz viscosity solutions, is omitted as instructed because it requires the
  variant of the comparison principle from Remark 1.21 that is not yet in the library.

## New definitions needing owner approval

Two definitions in `lean/PDEBase/HamiltonJacobi/PerronStatic.lean`:
- `PDEBase.HamiltonJacobi.perronStaticSubsolutions`
- `PDEBase.HamiltonJacobi.perronStaticSupremum`

## Faithfulness to the book's proof

The proof follows Tran (`chapter1-HJ.tex`, lines 1530–1579) step by step:
- `-C₀` is an admissible subsolution, so the family is nonempty and `u ∈ [-C₀, C₀]`.
- Pointwise supremum of `C₁`-Lipschitz functions is `C₁`-Lipschitz, hence continuous.
- Subsolution property follows from Lemma 1.29 (`isStaticViscositySubsolution_sSup`).
- Supersolution property is proved by contradiction via a `C¹` test function `φ` touching `u`
  strictly from below at `x₀` (shifting `φ` so `φ(x₀) = u(x₀)` and `φ < u` on a punctured
  neighborhood of `x₀`).
  - Case 1 (`u(x₀) = C₀`): `φ` touches the constant supersolution `C₀` from below at `x₀`.
  - Case 2 (`u(x₀) < C₀`): choose `r > 0` and `ε > 0` small enough that on `closedBall x₀ r`,
    `φ + ε < C₀`, `(φ + ε) + H(·, Dφ) < 0`, `‖Dφ‖ ≤ C₁` (using `H ≤ C₀ + 1 → ‖p‖ ≤ C₁`), and
    `φ + ε < u` on `sphere x₀ r` (vacuously true when `n = 0`). The bump
    `ubar = max u (φ + ε)` on `ball x₀ r` and `u` outside is proved `C₁`-Lipschitz by gluing the
    `C₁`-Lipschitz bounds on `closedBall x₀ r` and `(ball x₀ r)ᶜ` along line segments crossing
    `sphere x₀ r`, and is proved a viscosity subsolution locally using
    `isStaticViscositySubsolution_max` inside `ball x₀ r` and local agreement `ubar =ᶠ[𝓝 y] u`
    outside (including on `sphere x₀ r`, where `φ + ε < u` by continuity).

## Misprints and open questions

- No new misprints were found in lines 1506–1579 of `chapter1-HJ.tex`.
- Note that the book writes `C₁ > 0` (line 1514); in Lean we use `C₁ : ℝ≥0`, which also covers
  the degenerate case `n = 0` without a separate hypothesis.

## Verification

- `lake build PDEBase.HamiltonJacobi.PerronStatic check_axioms`: passed (no warnings beyond the
  standard Mathlib `module` import notice).
- `lake exe check_axioms PDEBase.HamiltonJacobi.PerronStatic`: `check_axioms: OK (150 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (23374 declarations in 1055 modules)`,
  `check_axioms: OK (18661 declarations)`, `coherence: 986 notes, 0 problems`).
