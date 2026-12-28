# Report: `TRAN-SUP-CONVOLUTION-SUBSOLUTION`

## Summary

Formalized Example F.3 (`appendix-sup-convolution.tex`, lines 115–144) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, in `lean/PDEBase/HamiltonJacobi/SupConvolutionSubsolution.lean`, with proposal `docs/proposals/TRAN-SUP-CONVOLUTION-SUBSOLUTION.md`.

## What was stated and proved

All public declarations live in `namespace PDEBase.HamiltonJacobi` inside `lean/PDEBase/HamiltonJacobi/SupConvolutionSubsolution.lean`:

1. `quadraticSupConvolution_isStaticViscositySubsolution_shift` (`eq: HJ sup-conv 2`, lines 128–130): `u^ε` is a static viscosity subsolution of `H(x + ε • Du^ε, Du^ε) ≤ 0` on `ℝⁿ`.
2. `quadraticSupConvolution_isStaticViscositySubsolution_norm_le` (lines 132–134): `u^ε` is a static viscosity subsolution of `‖Du^ε‖ - δ / ε ≤ 0` on `ℝⁿ`, where `δ = 2 * √(M * ε)`.
3. `lipschitzWith_quadraticSupConvolution` (line 135): `u^ε` is globally Lipschitz on `ℝⁿ` with Lipschitz constant `δ / ε = 2 * √(M * ε) / ε`.
4. `quadraticSupConvolution_isStaticViscositySubsolution_min` (lines 136–143): for continuous `H`, `u^ε` is a static viscosity subsolution of `H̃(x, Du^ε) ≤ 0` on `ℝⁿ`, where `H̃(x, p) = sInf ((fun z => H (x + z) p) '' Metric.closedBall 0 δ)` (attained as a minimum by continuity of `H` on the compact closed ball).
5. `quadraticSupConvolution_isStaticViscositySubsolution_modulus`: explicit spatial-modulus error corollary `H(x, Du^ε) - ω ≤ 0` when `|H(x + z, p) - H(x, p)| ≤ ω` on `‖z‖ ≤ δ`, `‖p‖ ≤ δ / ε`.

## Reuse of Mathlib and existing library

- Reused `AnalysisBase.Convex.quadraticSupConvolution`, `exists_quadraticSupConvolution_eq_sub`, and `quadraticSupConvolution_isSupergradient_norm_le_and_shift` (Proposition F.2(iii)) from `AnalysisBase.Convex.QuadraticSupConvolution` / `QuadraticSupConvolutionDifferentials`.
- Reused `IsStaticViscositySubsolution` from `PDEBase.HamiltonJacobi.StaticViscosity`.
- No new definitions were introduced.

## Adherence to Tran's proof

- All subsolution claims follow directly from Proposition F.2(iii) (`quadraticSupConvolution_isSupergradient_norm_le_and_shift`), exactly as in `appendix-sup-convolution.tex` lines 126–143.
- For global Lipschitz continuity with constant `δ / ε`, we prove the single-step inequality `u^ε(z₁) - u^ε(z₂) ≤ (δ / ε) * ‖z₁ - z₂‖ + ‖z₁ - z₂‖² / (2 * ε)` directly from `exists_quadraticSupConvolution_eq_sub`, telescope over `N` equal subdivisions of `[x₁, x₂]`, and let `N → ∞`.
- No misprints were found in Example F.3.

## Verification

- `lake build PDEBase.HamiltonJacobi.SupConvolutionSubsolution check_axioms`: `Build completed successfully (9059 jobs)` with zero style warnings.
- `lake exe check_axioms PDEBase.HamiltonJacobi.SupConvolutionSubsolution`: `check_axioms: OK (124 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (22602 declarations in 1021 modules)`, `check_axioms: OK (17889 declarations)`, `coherence: 986 notes, 0 problems`).
