# Report: TRAN-STATIC-TEST-FUNCTIONS

## Summary

All four equivalent test-function characterizations of static viscosity subsolutions, supersolutions, and solutions (Definition 1.9, `viscos_sup_sub`, `chapter1-HJ.tex`, lines 475–486 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, via Theorem 1.8) have been stated in `docs/proposals/TRAN-STATIC-TEST-FUNCTIONS.md` and proved in `lean/PDEBase/HamiltonJacobi/StaticViscosityTest.lean` (namespace `PDEBase.HamiltonJacobi`), with no `sorry`, no extra axioms, and no metaprogramming.

## What was stated and proved

In `lean/PDEBase/HamiltonJacobi/StaticViscosityTest.lean` (matching the exact signatures in `docs/proposals/TRAN-STATIC-TEST-FUNCTIONS.md`):

1. **`C¹(Ω)` test functions** (`ContDiffOn ℝ 1 φ Ω`):
   - `isStaticViscositySubsolution_iff_contDiffOn`
   - `isStaticViscositySupersolution_iff_contDiffOn`
   - `isStaticViscositySolution_iff_contDiffOn`
2. **Globally `C¹` test functions** (`ContDiff ℝ 1 φ`):
   - `isStaticViscositySubsolution_iff_contDiff`
   - `isStaticViscositySupersolution_iff_contDiff`
   - `isStaticViscositySolution_iff_contDiff`
3. **Strict local extrema only** (`∀ᶠ y in 𝓝[≠] x₀, u y - φ y < u x₀ - φ x₀` / `u x₀ - φ x₀ < u y - φ y`, by adding `± ‖y - x₀‖²` to `φ`):
   - `isStaticViscositySubsolution_iff_contDiff_strictLocalMax`
   - `isStaticViscositySupersolution_iff_contDiff_strictLocalMin`
   - `isStaticViscositySolution_iff_contDiff_strictLocal`
4. **Smooth (`C^∞` and `C^∞(Ω)`) test functions** when `F` is continuous on `Ω × ℝ × ℝⁿ` (via the mollification argument of `ViscosityBasics.lean`, with a separate `n = 0` branch since `EuclideanSpace ℝ (Fin 0)` is a subsingleton):
   - `isStaticViscositySubsolution_iff_contDiff_infty`, `isStaticViscositySupersolution_iff_contDiff_infty`, `isStaticViscositySolution_iff_contDiff_infty`
   - `isStaticViscositySubsolution_iff_contDiffOn_infty`, `isStaticViscositySupersolution_iff_contDiffOn_infty`, `isStaticViscositySolution_iff_contDiffOn_infty`

## New definitions needing owner approval

None. All theorems use the existing definitions `IsStaticViscositySubsolution`, `IsStaticViscositySupersolution`, and `IsStaticViscositySolution` from `PDEBase.HamiltonJacobi.StaticViscosity`.

## What Mathlib and the library already had

- `PDEBase.HamiltonJacobi.StaticViscosity`: defines `IsStaticViscositySubsolution`, `IsStaticViscositySupersolution`, and `IsStaticViscositySolution`.
- `PDEBase.HamiltonJacobi.FrechetTouching`: proves all four forms of Theorem 1.8 (`mem_frechetSuperdiff_iff_exists_contDiff_isLocalMax`, `mem_frechetSuperdiff_iff_exists_contDiffOn_isLocalMax`, `mem_frechetSubdiff_iff_exists_contDiff_isLocalMin`, `mem_frechetSubdiff_iff_exists_contDiffOn_isLocalMin`).
- `PDEBase.HamiltonJacobi.ViscosityBasics`: provided the mollification template (`ContDiffBump.convolution_tendsto_right`, `HasCompactSupport.hasFDerivAt_convolution_right`) for the smooth test-function equivalence.
- Mathlib: `ContDiffBump`, `contDiff_norm_sq`, `HasFDerivAt.norm_sq`, `InnerProductSpace.toDual`, `PiLp.norm_single`.

## Deviations from the book's proof

None. Forms 1 and 2 follow immediately from Theorem 1.8 (`FrechetTouching.lean`), Form 3 adds `± ‖y - x₀‖²` to turn a local extremum into a strict local extremum without changing `gradient φ x₀`, and Form 4 transfers the mollification proof from `ViscosityBasics.lean` (handling `n = 0` explicitly because every function on `EuclideanSpace ℝ (Fin 0)` is constant and hence smooth).

## Misprints found

None in `chapter1-HJ.tex`, lines 475–486.

## What is left / uncertainties

All Lean statements and proofs are complete and verified by `lake build`, `check_axioms`, and `check_replay`. However, `python3 tools/mfg.py check` could not complete its final `export:production` step because the host disk (`/System/Volumes/Data`) ran out of free space (`OSError: [Errno 28] No space left on device`).

## Verification

- `lake build PDEBase.HamiltonJacobi.StaticViscosityTest check_axioms`: succeeded with zero errors and zero style warnings.
- `lake exe check_axioms PDEBase.HamiltonJacobi.StaticViscosityTest`: `check_axioms: OK (91 declarations)`.
- `python3 tools/mfg.py check`: `check_replay: OK (22568 declarations in 1021 modules), in 180 s`, then failed during `export:production` (`publish` of `production.json`) with `OSError: [Errno 28] No space left on device`.
