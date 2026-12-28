# Report: TRAN-EIKONAL-EXAMPLES

## Summary

Formalized three items from Chapter 1 (`chapter1-HJ.tex`) of Hung V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications*: Exercise 7 (reflection `u ↦ -u`, lines 587–599), Exercise 6
(`Exercise 1.5`, Fréchet differentials of `‖x‖` and the eikonal equation in `B(0, 1)`, lines
578–585), and Example 1.4 / Exercise 1(a) (`Exercise 1.1`, nonexistence of a classical solution
on `[-1, 1]` and viscosity (sub)solutions `1 - |x|`, `|x| - 1` on `(-1, 1)`, lines 205–225,
348–359).

Files written:
- `lean/PDEBase/HamiltonJacobi/EikonalExamples.lean`
- `docs/proposals/TRAN-EIKONAL-EXAMPLES.md`
- `delegated/TRAN-EIKONAL-EXAMPLES/REPORT.md`

## What was stated and proved

All declarations live in `PDEBase.HamiltonJacobi`
(`lean/PDEBase/HamiltonJacobi/EikonalExamples.lean`):

1. **Item 3 — Exercise 7 (`chapter1-HJ.tex`, lines 587–599)**:
   - `isStaticViscositySubsolution_neg_iff`: `-u` is a subsolution of `-F(x, -r, -p) = 0` iff `u`
     is a supersolution of `F(x, r, p) = 0`.
   - `isStaticViscositySupersolution_neg_iff`: `-u` is a supersolution of `-F(x, -r, -p) = 0` iff
     `u` is a subsolution of `F(x, r, p) = 0`.
   - `isStaticViscositySolution_neg_iff`: `-u` is a solution of `-F(x, -r, -p) = 0` iff `u` is a
     solution of `F(x, r, p) = 0`.
2. **Item 2 — Exercise 6 (`Exercise 1.5`, `chapter1-HJ.tex`, lines 578–585)**:
   - `frechetSubdiff_norm_zero`: `D⁻(‖·‖)(0) = closedBall 0 1`.
   - `frechetSuperdiff_norm_zero` (for `0 < n`): `D⁺(‖·‖)(0) = ∅`.
   - `frechetDifferentials_norm_of_ne_zero`: for `x ≠ 0`, `D⁺(‖·‖)(x) = D⁻(‖·‖)(x) = {‖x‖⁻¹ • x}`.
   - `norm_isStaticViscositySubsolution_eikonal`: `‖x‖` is a static viscosity subsolution of
     `‖Du‖ - 1 = 0` on `ℝⁿ`.
   - `norm_not_isStaticViscositySupersolution_eikonal` and `norm_not_isStaticViscositySolution_eikonal`:
     `‖x‖` is not a supersolution (hence not a solution) of `‖Du‖ - 1 = 0` in `B(0, 1)`.
   - `neg_norm_isStaticViscositySolution_eikonal` (for `0 < n`): `-‖x‖` is a static viscosity
     solution of `‖Du‖ - 1 = 0` in `B(0, 1)` (proved via Exercise 7 reflection).
3. **Item 1 — Example 1.4 & Exercise 1(a) (`Exercise 1.1`, `chapter1-HJ.tex`, lines 205–225, 348–359)**:
   - `not_exists_classical_eikonal_1d`: no `u : ℝ → ℝ` continuous on `[-1, 1]` and differentiable
     on `(-1, 1)` satisfies `u(-1) = u(1) = 0` and `|u'(x)| = 1` on `(-1, 1)`.
   - `one_sub_abs_isStaticViscositySolution_eikonal_1d`: `1 - |x 0|` is a static viscosity
     solution of `‖Du‖ - 1 = 0` on `{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo (-1) 1}`.
   - `abs_sub_one_isStaticViscositySubsolution_eikonal_1d` and
     `abs_sub_one_not_isStaticViscositySupersolution_eikonal_1d`: `|x 0| - 1` is a subsolution and
     not a supersolution on `{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo (-1) 1}`.

## What Mathlib or the library already had

- Static viscosity predicates: `PDEBase.HamiltonJacobi.StaticViscosity`.
- Fréchet super- and subdifferentials, singleton-gradient characterization, and negation duality:
  `AnalysisBase.Convex.FrechetDifferentials` (`isSupergradient_iff_neg_isSubgradient_neg`,
  `frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient`).
- Rolle's theorem: Mathlib's `exists_deriv_eq_zero`.

## What is left and why

Nothing is left out: all three items are proved without `sorry`. Exercise 1(b) was explicitly
excluded by `TASK.md`.

## New definitions needing owner approval

None.

## Proof descriptions and notes

- **Exercise 7**: follows directly from `isSupergradient_iff_neg_isSubgradient_neg`, without using
  boundedness of `Ω` or continuity of `F` or `u`.
- **Exercise 6**:
  - `D⁻(‖·‖)(0) = closedBall 0 1`: Cauchy–Schwarz gives `⊇`; testing `h = t • p` for small `t > 0`
    gives `⊆`.
  - `D⁺(‖·‖)(0) = ∅` (for `0 < n`): testing `h = ± t • e` along a unit coordinate vector `e`
    gives `⟪p, e⟫ ≥ 1/2` and `⟪p, e⟫ ≤ -1/2`, contradiction. (Requires `0 < n` because for `n = 0`,
    `‖x‖ = 0` is constant and `D⁺(‖·‖)(0) = {0}`.)
  - `x ≠ 0`: differentiate `‖y‖ = √(‖y‖²)` via `HasFDerivAt.norm_sq` and `Real.hasDerivAt_sqrt`
    to get `gradient (‖·‖) x = ‖x‖⁻¹ • x`.
  - Eikonal statements: `0 ∈ D⁻(‖·‖)(0)` violates `‖0‖ - 1 ≥ 0` for `‖x‖`; reflection (Exercise 7)
    reduces `-‖x‖` solving `‖p‖ - 1 = 0` to `‖x‖` solving `1 - ‖p‖ = 0`.
- **Example 1.4 & Exercise 1(a)**:
  - Nonexistence of a differentiable solution follows from Rolle's theorem (`exists_deriv_eq_zero`),
    yielding `c ∈ (-1, 1)` with `deriv u c = 0`, contradicting `|deriv u c| = 1`.
  - The 1D viscosity results follow directly from Exercise 6 with `n = 1` using `‖x‖ = |x 0|` and
    shift invariance of Fréchet differentials under adding a constant.

## Misprints and open questions

- No new misprints were found in `chapter1-HJ.tex`, lines 205–225, 348–359, and 578–599.

## Verification

- `lake build PDEBase.HamiltonJacobi.EikonalExamples check_axioms`: passed (no warnings beyond the
  standard Mathlib `module` import notice).
- `lake exe check_axioms PDEBase.HamiltonJacobi.EikonalExamples`: `check_axioms: OK (80 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (23499 declarations in 1060 modules)`,
  `check_axioms: OK (18786 declarations)`, `coherence: 986 notes, 0 problems`).
