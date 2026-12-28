# Report: TRAN-STATIC-COMPARISON-LIPSCHITZ

## Summary

Formalized item 3 of Remark 1.21 (`rem:2-comment`, `chapter1-HJ.tex`, lines 999–1017) of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*: comparison principle for
`u + H(x, Du) = 0` on `ℝⁿ` when `H` is uniformly continuous on `ℝⁿ × B(0, R)` for every `R > 0`
and one of `u, v` is globally Lipschitz, together with the uniqueness corollary.

Files written:
- `lean/PDEBase/HamiltonJacobi/StaticComparisonLipschitz.lean`
- `docs/proposals/TRAN-STATIC-COMPARISON-LIPSCHITZ.md`
- `delegated/TRAN-STATIC-COMPARISON-LIPSCHITZ/REPORT.md`

## What was stated and proved

All declarations live in `PDEBase.HamiltonJacobi`
(`lean/PDEBase/HamiltonJacobi/StaticComparisonLipschitz.lean`):

1. `staticViscosity_comparison_of_lipschitz_right` (Remark 1.21, item 3, `v` Lipschitz): if `H`
   is uniformly continuous on `ℝⁿ × B(0, R)` for every `R > 0`, `u` is a bounded continuous
   static viscosity subsolution, and `v` is a bounded `L`-Lipschitz static viscosity
   supersolution of `u + H(x, Du) = 0` on `ℝⁿ`, then `u x ≤ v x` for all `x`.
2. `staticViscosity_comparison_of_lipschitz_left` (Remark 1.21, item 3, `u` Lipschitz): the
   symmetric comparison result with `u` `L`-Lipschitz and `v` bounded continuous, proved from
   `staticViscosity_comparison_of_lipschitz_right` by negation symmetry.
3. `staticViscosity_unique_of_lipschitz` (Corollary): two bounded continuous static viscosity
   solutions of `u + H(x, Du) = 0` on `ℝⁿ`, one of which is globally Lipschitz, are equal.

## What Mathlib or the library already had

- Static viscosity definitions: `PDEBase.HamiltonJacobi.StaticViscosity`.
- Negation duality of Fréchet sub- and superdifferentials:
  `AnalysisBase.Convex.FrechetDifferentials` (`isSupergradient_iff_neg_isSubgradient_neg`).
- Theorem 1.18 (comparison under global Lipschitz conditions on `H`):
  `PDEBase.HamiltonJacobi.StaticComparison`. Its four private helper lemmas
  (`mem_frechetSuperdiff_of_hasFDerivAt_isMax`, `mem_frechetSubdiff_of_hasFDerivAt_isMin`,
  `hasFDerivAt_doubling_x`, `hasFDerivAt_doubling_y`) were restated here without modifying
  `StaticComparison.lean`; making those four lemmas public in `StaticComparison.lean` (or a
  shared helper file) would remove the duplication in a future cleanup.

## What is left and why

Nothing is left out: both comparison cases and the uniqueness corollary are proved without
`sorry`. Item 2 of Remark 1.21 (modifying `H` outside a ball) was explicitly excluded by
`TASK.md`.

## New definitions needing owner approval

None.

## Faithfulness to the book's proof and symmetry

- **`v` Lipschitz (`staticViscosity_comparison_of_lipschitz_right`)**: follows Tran's sketch in
  Remark 1.21, item 3 (modifying Theorem 1.18, `StaticComparison.lean`). Using the same doubled
  function `Φ(x, y) = u(x) - v(y) - ‖x - y‖² / ε² - ε (‖x‖² + ‖y‖²)`, Step 2 (`Φ(xε, yε) ≥
  Φ(xε, xε)`) combined with `LipschitzWith L v` and `ε (‖xε‖² - ‖yε‖²) ≤ 4 √M √ε ‖xε - yε‖`
  gives `‖xε - yε‖ / ε² ≤ L + 1` as soon as `4 √M √ε ≤ 1`. Thus the perturbed test momenta
  `pε = (2 / ε²)(xε - yε) + 2 ε xε` and `qε = (2 / ε²)(xε - yε) - 2 ε yε` both remain inside
  the fixed ball `Metric.ball 0 (2 L + 4)` while `dist (yε, qε) (xε, pε) < δ_H`, and uniform
  continuity of `H` on `ℝⁿ × B(0, 2 L + 4)` gives the contradiction.
- **`u` Lipschitz (`staticViscosity_comparison_of_lipschitz_left`)**: follows directly from
  `staticViscosity_comparison_of_lipschitz_right` by the exact negation symmetry
  `(u', v', H') = (-v, -u, fun x p => -H x (-p))`, which preserves boundedness, continuity,
  `LipschitzWith L`, uniform continuity on `ℝⁿ × B(0, R)`, and swaps sub- and supersolutions.
- **Sharpness of hypotheses**: neither `bdd_ball` (boundedness of `H` on `ℝⁿ × B(0, R)`) nor
  uniform continuity of the non-Lipschitz function enters the proof — `uc_ball` alone (directly
  available as `hH.uc_ball` for any `IsCoerciveStaticHamiltonian H`) and continuity of the
  non-Lipschitz function suffice.

## Misprints and open questions

- No new misprints beyond those already recorded in `paper_registry/misprints/Tran2021.md`
  (rows 4 and 5 for Remark 1.21).

## Verification

- `lake build PDEBase.HamiltonJacobi.StaticComparisonLipschitz check_axioms`: passed.
- `lake exe check_axioms PDEBase.HamiltonJacobi.StaticComparisonLipschitz`:
  `check_axioms: OK (58 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (23477 declarations in 1060 modules)`,
  `check_axioms: OK (18764 declarations)`, `coherence: 986 notes, 0 problems`).
