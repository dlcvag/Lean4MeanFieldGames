# Report: `TRAN-AE-SUBSOLUTIONS`

## Summary

Formalized Theorem 2.32 (`Lec18 - thm1`, `chapter2-HJ.tex`, lines 1158–1166; proof at lines 1168–1205) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (due to Barron and Jensen), together with the static viscosity subsolution stability lemma under locally uniform convergence, in `lean/PDEBase/HamiltonJacobi/ConvexSubsolutions.lean`, with proposal `docs/proposals/TRAN-AE-SUBSOLUTIONS.md`.

## What was stated and proved

All public declarations live in `namespace PDEBase.HamiltonJacobi` inside `lean/PDEBase/HamiltonJacobi/ConvexSubsolutions.lean`:

1. `isStaticViscositySubsolution_of_tendstoLocallyUniformly`: Stability of static viscosity subsolutions of `F(x, u, Du) - err k ≤ 0` on an open set `Ω ⊆ ℝⁿ` under locally uniform convergence `u k → v` and `err k → 0`, for continuous `F` on `Ω × ℝ × ℝⁿ`.
2. `isStaticViscositySubsolution_iff_ae_of_convex` (Theorem 2.32): For `λ ∈ ℝ`, `H : ℝⁿ → ℝⁿ → ℝ` bounded and uniformly continuous on `ℝⁿ × B(0, R)` (`R > 0`) and convex in `p`, and `K`-Lipschitz `u : ℝⁿ → ℝ`, `u` is a static viscosity subsolution of `λ u + H(x, Du) = 0` on `ℝⁿ` if and only if `λ u(x) + H(x, ∇u(x)) ≤ 0` for Lebesgue-almost every `x ∈ ℝⁿ`.

## Reuse of Mathlib and existing library

- Reused `IsStaticViscositySubsolution`, `isStaticViscositySubsolution_of_contDiffOn`, and `staticViscositySubsolution_le_zero_of_differentiableAt` from `PDEBase.HamiltonJacobi.StaticViscosity`.
- Reused `isStaticViscositySubsolution_iff_contDiff` and `isStaticViscositySubsolution_iff_contDiff_strictLocalMax` from `PDEBase.HamiltonJacobi.StaticViscosityTest`.
- Reused `exists_isLocalMax_subseq_tendsto_of_strictLocalMax` (Lemma 1.12) from `PDEBase.HamiltonJacobi.StrictExtremaStability`.
- Reused `bumpKernel` and its smoothness/nonnegativity/support/integral lemmas from `AnalysisBase.Lp.BumpKernel`.
- Reused `contDiff_mollify_lipschitz`, `abs_mollify_sub_le`, `convexOn_map_gradient_mollify_modulus_le`, and `lipschitz_weak_gradient` from `AnalysisBase.Sobolev.LipschitzMollification` / `AnalysisBase.Sobolev.LipschitzWeak`.
- Reused Rademacher's theorem (`LipschitzWith.ae_differentiableAt`) from Mathlib.
- No new definitions were introduced.

## Adherence to Tran's proof and hypotheses

- The forward direction `(i) → (ii)` combines `LipschitzWith.ae_differentiableAt` with `staticViscositySubsolution_le_zero_of_differentiableAt`.
- The converse `(ii) → (i)` follows Tran's proof (`chapter2-HJ.tex`, lines 1170–1204) verbatim: mollify `u` by `bumpKernel volume r_k` with `r_k → 0` chosen from the uniform continuity modulus of `H` on `ℝⁿ × B(0, K + 1)` for error `1 / (k + 1)`, apply `convexOn_map_gradient_mollify_modulus_le` to obtain smooth classical subsolutions `u_k` of `λ u_k + H(x, Du_k) - 1 / (k + 1) ≤ 0`, and pass to the limit using `abs_mollify_sub_le` and `isStaticViscositySubsolution_of_tendstoLocallyUniformly`.
- Neither `λ ≥ 0` nor coercivity of `H` from Tran's section standing assumptions (`\eqref{con:H-coercive-convex}`, lines 1066–1078) is used in the proof of Theorem 2.32 (since `u` is already assumed Lipschitz), so both unused hypotheses are omitted.
- No misprints were found in Theorem 2.32 or its proof.

## Verification

- `lake build PDEBase.HamiltonJacobi.ConvexSubsolutions check_axioms`: `Build completed successfully (9062 jobs)` with zero style warnings.
- `lake exe check_axioms PDEBase.HamiltonJacobi.ConvexSubsolutions`: `check_axioms: OK (163 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (22910 declarations in 1036 modules)`, `check_axioms: OK (18197 declarations)`, `coherence: 986 notes, 0 problems`).
