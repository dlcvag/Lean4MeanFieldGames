# Report: TRAN-SUBGRADIENT-SOLUTIONS

## Summary

Formalized Theorem 2.34 (`Lec18 - thm2`, `chapter2-HJ.tex`, lines 1220–1231; proof at lines
1236–1272) and Corollary 2.36 (`cor: inf stability`, `chapter2-HJ.tex`, lines 1332–1339) of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*.

Files written:
- `lean/PDEBase/HamiltonJacobi/ConvexSolutions.lean`
- `docs/proposals/TRAN-SUBGRADIENT-SOLUTIONS.md`
- `delegated/TRAN-SUBGRADIENT-SOLUTIONS/REPORT.md`

## What was stated and proved

All declarations live in `PDEBase.HamiltonJacobi`
(`lean/PDEBase/HamiltonJacobi/ConvexSolutions.lean`):

1. `isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_convex` (Theorem 2.34): for `λ ∈ ℝ`
   and `H : ℝⁿ → ℝⁿ → ℝ` bounded and uniformly continuous on `ℝⁿ × B(0, R)` (`R > 0`) and convex
   in `p`, a `K`-Lipschitz function `u : ℝⁿ → ℝ` is a static viscosity solution of
   `λ u + H(x, Du) = 0` on `ℝⁿ` if and only if `λ u(x) + H(x, p) = 0` for every `x ∈ ℝⁿ` and
   every `p ∈ D⁻u(x)`.
2. `isStaticViscositySolution_min_of_convex` (Corollary 2.36(i)): under the same hypotheses on
   `λ` and `H`, the pointwise minimum of two Lipschitz static viscosity solutions of
   `λ u + H(x, Du) = 0` on `ℝⁿ` is a static viscosity solution.
3. `isStaticViscositySolution_iInf_of_convex` (Corollary 2.36(ii)): under `λ ≥ 0`,
   `IsCoerciveStaticHamiltonian H`, and convexity of `H` in `p`, if `{f i}_{i ∈ ι}` (`ι`
   nonempty) is a family of Lipschitz static viscosity solutions of `λ u + H(x, Du) = 0` on `ℝⁿ`
   whose pointwise infimum `u x = ⨅ i, f i x` is finite (pointwise bounded below), then `u` is a
   static viscosity solution of `λ u + H(x, Du) = 0` on `ℝⁿ`.

## What Mathlib or the library already had

- Theorem 2.32 (a.e. characterization of Lipschitz subsolutions for convex `H`):
  `PDEBase.HamiltonJacobi.ConvexSubsolutions` (`isStaticViscositySubsolution_iff_ae_of_convex`).
- Static viscosity definitions and consistency at points of differentiability:
  `PDEBase.HamiltonJacobi.StaticViscosity`.
- Fréchet sub- and superdifferentials and negation duality:
  `AnalysisBase.Convex.FrechetDifferentials` (`isSupergradient_iff_neg_isSubgradient_neg`,
  `frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient`).
- Lemma 1.29 (supremum of static viscosity subsolutions):
  `PDEBase.HamiltonJacobi.StaticSupremum` (`isStaticViscositySubsolution_iSup`).
- Coercivity assumption `\eqref{con:H-coercive}`, sublevel momentum bound, and uniform bound
  `|u| ≤ sup |H(·, 0)|`: `PDEBase.HamiltonJacobi.StaticLipschitz`
  (`IsCoerciveStaticHamiltonian`, `staticViscosity_abs_le_sup_zero`), together with Lemma 1.33
  (`AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le`).

## What is left and why

Nothing is left out: Theorem 2.34 and both parts of Corollary 2.36 are proved without `sorry`.

## New definitions needing owner approval

None.

## Faithfulness to the book's proof

- **Theorem 2.34**: follows Tran's proof (`chapter2-HJ.tex`, lines 1236–1272) step by step.
  - `(→)`: set `v = -u` and `K(x, q) = λ u(x) + H(x, -q)`. Since `u` is `K_u`-Lipschitz and
    satisfies `λ u(x) + H(x, ∇u(x)) = 0` a.e., boundedness of `H` on `ℝⁿ × B(0, K_u + 1)`
    implies `|λ u(x)| ≤ M₀` a.e., hence everywhere by continuity of `u`. Together with
    Lipschitzness of `λ u`, this rigorously verifies that `K` is bounded and uniformly continuous
    on every `ℝⁿ × B(0, R)` and convex in `q`. Theorem 2.32 with `λ = 0` applied to `v` and `K`
    yields `K(x, -p) ≤ 0` for all `-p ∈ D⁺v(x)`, i.e., `λ u(x) + H(x, p) ≤ 0` for all
    `p ∈ D⁻u(x)`. Combining with the supersolution inequality gives equality.
  - `(←)`: supersolution holds by definition; Rademacher's theorem gives
    `λ u(x) + H(x, ∇u(x)) = 0` a.e., and Theorem 2.32 yields the subsolution property.
- **Corollary 2.36(i)**: `min u₁ u₂` is `(max K₁ K₂)`-Lipschitz; any `p ∈ D⁻(min u₁ u₂)(x)` lies
  in `D⁻u₁(x)` (if `u₁ x ≤ u₂ x`) or `D⁻u₂(x)` (otherwise), so `λ min(u₁, u₂)(x) + H(x, p) = 0`
  by Theorem 2.34, and Theorem 2.34 concludes.
- **Corollary 2.36(ii)** (left as an exercise in Tran, line 1350): coercivity and `λ ≥ 0` give a
  uniform Lipschitz constant `C₁` for all `f i` (via `hH.exists_norm_le_of_le 0` when `λ = 0`,
  and via rescaling `H / λ` and `staticViscosity_abs_le_sup_zero` when `λ > 0`), so `u = ⨅ i, f i`
  is `C₁`-Lipschitz (and hence automatically continuous). Applying Lemma 1.29
  (`isStaticViscositySubsolution_iSup`) to `v i = -f i` for both `F₁(x, r, q) = -λ r + H(x, -q)`
  and `F₂(x, r, q) = λ r - H(x, -q)` yields `λ u(x) + H(x, p) = 0` for all `p ∈ D⁻u(x)`, and
  Theorem 2.34 concludes.

## Misprints and open questions

- No new misprints were found in `chapter2-HJ.tex`, lines 1220–1272 and 1332–1339.
- Note on Corollary 2.36(ii): the book states "provided $u$ is finite and continuous" without
  explicitly requiring the index set $I$ to be nonempty; in Lean `[Nonempty ι]` is required
  (otherwise `⨅ i, f i x = 0`, which need not be a solution), while continuity of `u` follows
  automatically from the uniform Lipschitz constant yielded by coercivity and `λ ≥ 0`.

## Verification

- `lake build PDEBase.HamiltonJacobi.ConvexSolutions check_axioms`: passed (no warnings beyond the
  standard Mathlib `module` import notice).
- `lake exe check_axioms PDEBase.HamiltonJacobi.ConvexSolutions`: `check_axioms: OK (229 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (23381 declarations in 1055 modules)`,
  `check_axioms: OK (18668 declarations)`, `coherence: 986 notes, 0 problems`).
