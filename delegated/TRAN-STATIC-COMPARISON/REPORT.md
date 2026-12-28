# Report: TRAN-STATIC-COMPARISON

## Summary

Theorem 1.18 (`Comparison principle for static equation`, `chapter1-HJ.tex`, lines 827–831; proof lines 840–941) and Corollary 1.20 (lines 957–960; proof lines 962–964) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, have been stated in `docs/proposals/TRAN-STATIC-COMPARISON.md` and proved in `lean/PDEBase/HamiltonJacobi/StaticComparison.lean` (namespace `PDEBase.HamiltonJacobi`), with no `sorry`, no extra axioms, and no metaprogramming.

## What was stated and proved

In `lean/PDEBase/HamiltonJacobi/StaticComparison.lean` (matching the exact signatures in `docs/proposals/TRAN-STATIC-COMPARISON.md`):

1. `staticViscosity_comparison` (Theorem 1.18): under the Lipschitz structure condition
   `|H x p - H y p| ≤ C * (1 + ‖p‖) * ‖x - y‖` and `|H x p - H x q| ≤ C * ‖p - q‖` (`C ≥ 0`),
   any bounded uniformly continuous static viscosity subsolution `u` and supersolution `v` of
   `u + H(x, Du) = 0` on `ℝⁿ` satisfy `u x ≤ v x` for all `x ∈ ℝⁿ`.
2. `staticViscosity_unique` (Corollary 1.20): under the same hypotheses, any two bounded uniformly
   continuous static viscosity solutions `u, v` of `u + H(x, Du) = 0` on `ℝⁿ` satisfy `u = v`.

## New definitions needing owner approval

None. Both theorems use `IsStaticViscositySubsolution`, `IsStaticViscositySupersolution`, and `IsStaticViscositySolution` from `PDEBase.HamiltonJacobi.StaticViscosity`.

## What Mathlib and the library already had

- `PDEBase.HamiltonJacobi.StaticViscosity`: defines `IsStaticViscositySubsolution`, `IsStaticViscositySupersolution`, and `IsStaticViscositySolution` on Fréchet super- and subdifferentials (`AnalysisBase.Convex.frechetSuperdiff`, `AnalysisBase.Convex.frechetSubdiff`).
- `PDEBase.HamiltonJacobi.ViscosityUniqueness`: proves the Cauchy-problem comparison principle (`viscosity_comparison`) under the analogous structure condition with continuous linear functionals; its style guided the hypotheses and boundedness/uniform-continuity formulation here.
- Mathlib: `IsCompact.exists_isMaxOn`, `HasFDerivAt.norm_sq`, `HasFDerivAt.isLittleO`, `Metric.uniformContinuous_iff`, `norm_sub_norm_le`.

## Deviations from the book's proof

None in mathematical substance. The proof of `staticViscosity_comparison` follows Tran's five-step doubling-of-variables proof (`chapter1-HJ.tex`, lines 840–941):
- Assume for contradiction that `v x₁ < u x₁` and set `σ := u x₁ - v x₁ > 0` (this gives `Φ^ε(x_ε, y_ε) ≥ Φ^ε(x₁, x₁) ≥ σ / 2` directly without taking `sup_x (u x - v x)` first).
- Attain the global maximum `(x_ε, y_ε)` of `Φ^ε(x, y) = u(x) - v(y) - ‖x - y‖² / ε² - ε(‖x‖² + ‖y‖²)` on a closed ball `B̄(0, R) × B̄(0, R)` where `Φ^ε ≤ Φ^ε(0, 0)` outside.
- Step 1 (`Φ^ε(x_ε, y_ε) ≥ Φ^ε(0, 0)`): deduce `‖x_ε - y_ε‖ ≤ 2 √M ε` and `ε(‖x_ε‖ + ‖y_ε‖) ≤ 4 √M √ε`.
- Step 2 (`Φ^ε(x_ε, y_ε) ≥ Φ^ε(x_ε, x_ε)`): deduce `‖x_ε - y_ε‖² / ε² ≤ (v(x_ε) - v(y_ε)) + 8 M ε √ε`.
- Steps 3–4: obtain `(2/ε²)(x_ε - y_ε) + 2ε x_ε ∈ D⁺u(x_ε)` and `(2/ε²)(x_ε - y_ε) - 2ε y_ε ∈ D⁻v(y_ε)` directly from the global extremum and `HasFDerivAt` of the quadratic test functions, and apply `hu_sub`, `hv_sup`.
- Step 5: subtract the two inequalities, apply the Lipschitz structure condition on `H`, and pick a single explicit `ε > 0` small enough that all four error terms sum to strictly less than `σ / 2`, yielding a contradiction.
- Corollary 1.20 (`staticViscosity_unique`): apply `staticViscosity_comparison` in both directions.

## Misprints found

None in `chapter1-HJ.tex`, lines 815–964.

## What is left / uncertainties

Nothing is left unproved for this packet.

## Verification

- `lake build PDEBase.HamiltonJacobi.StaticComparison check_axioms`: succeeded with zero errors and zero style warnings.
- `lake exe check_axioms PDEBase.HamiltonJacobi.StaticComparison`: `check_axioms: OK (55 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (22578 declarations in 1021 modules)`, `check_axioms: OK (17865 declarations)`, `coherence: 986 notes, 0 problems`, both book PDFs built).
