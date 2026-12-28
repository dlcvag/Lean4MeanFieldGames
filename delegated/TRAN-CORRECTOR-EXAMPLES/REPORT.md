# Report: `TRAN-CORRECTOR-EXAMPLES`

## Summary

All five items requested in `TASK.md` from Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-periodic.tex`, Examples 4.41, 4.42, 4.43, and Proposition 4.44 uniqueness part; `chapter-almostperiodic.tex`, Example 5.9) have been stated in `docs/proposals/TRAN-CORRECTOR-EXAMPLES.md` and proved without `sorry` in `lean/PDEBase/HamiltonJacobi/CorrectorExamples.lean` (namespace `PDEBase.HamiltonJacobi`).

## What Was Stated and Proved

1. **Example 4.41 (`ex: nonuniqueness cell 1`, `chapter-periodic.tex`, lines 2742–2761):**
   - `example_cell_nonuniqueness_quadratic`: for `ℤⁿ`-periodic `φ ∈ C¹(ℝⁿ)` and `H(y, p) = ⟪p, p - ∇φ(y)⟫`, every constant `C₁` and every translate `φ + C₂` is `C¹`, `ℤⁿ`-periodic, a classical solution, and a static viscosity solution of `H(y, Dv) = 0`.
2. **Example 4.42 (`ex: nonuniqueness cell 2`, `chapter-periodic.tex`, lines 2773–2822):**
   - `example_cell_nonuniqueness_cos`: for `V(y) = 1 - cos(4πy)` in 1D, both `v₁ = correctorEx2V1` and its half-period translate `v₂ = correctorEx2V2` are `C¹`, `1`-periodic, classical and static viscosity solutions of `|v'| - V = 0`, and `v₁ - v₂` is not constant.
3. **Example 4.43 (`ex: nonuniqueness cell 3`, `chapter-periodic.tex`, lines 2827–2863):**
   - `existsUnique_ybar_ex3`: for `0 < p < 1`, there exists a unique `ybar ∈ (1/2, 1)` such that `p = (∫_0^{ybar} V) - (∫_{ybar}^1 V)` (proved by IVT and strict monotonicity on `[1/2, 1]`).
   - `example_cell_nonuniqueness_cos_nonzero`: both `v₁ = correctorEx3V1 p ybar` and `v₂ = correctorEx3V2 p ybar` are continuous, `1`-periodic static viscosity solutions of `|p + v'| - V = 0` (smooth away from `ybar + ℤ`, including a smooth join at `0` where `V(0) = 0`, and a downward corner at `ybar + ℤ` where `D⁻v₁` is empty and `D⁺v₁ = [-V(ybar) - p, V(ybar) - p]`), and `v₁ - v₂` is not constant (since `v₂` is differentiable at `ybar` whereas `v₁` is not).
4. **Proposition 4.44, uniqueness part (`chapter-periodic.tex`, lines 2875–2918):**
   - `cell_1d_deriv_eq_of_ge_mean`: for continuous `1`-periodic `V ≥ 0` with mean `⟨V⟩ = ∫_0^1 V` and `|p| ≥ ⟨V⟩`, every Lipschitz `1`-periodic viscosity solution `v` of `|p + v'| - V = |p| - ⟨V⟩` is `C¹` on `ℝ` with `v'(y) = ±(V(y) - ⟨V⟩)` everywhere (with the sign of `p`), proved following the book's integration + equality case of the triangle inequality argument (and domain reflection `y ↦ -y` for `p < 0`).
   - `cell_1d_unique_up_to_const_of_ge_mean`: any two such solutions differ by a constant.
   - `cell_1d_primitive_isSolution_of_ge_mean`: the explicit primitive `v₀(y) = ∫_0^y ±(V - ⟨V⟩)` is `C¹`, `1`-periodic, and a classical and static viscosity solution.
5. **Example 5.9 (`chapter-almostperiodic.tex`, lines 308–319):**
   - `example_almostperiodic_linear_correctors`: for continuous `H : ℝⁿ → ℝ` and every `q ∈ ℝⁿ`, `v_q(y) = ⟪q, y⟫` is `C¹`, a classical and static viscosity solution of `H(Dv) = H(q)`, and bounded on `ℝⁿ` if and only if `q = 0`.

## Omitted Items (Per `TASK.md`)

- **Minimum stability (`min(C₁, φ + C₂)` and `min(v₁ + C₁, v₂ + C₂)`):** Corollary 2.36 (`TRAN-SUBGRADIENT-SOLUTIONS`) is not present in this clone, so the minimum-of-solutions corollaries were omitted as instructed in `TASK.md`.
- **Effective Hamiltonian `H̄`:** Not defined here; each result states the explicit constant (`0`, `|p| - ⟨V⟩`, `H(q)`).

## Reuse vs. New Proofs

- **Reused from the library:**
  - `AnalysisBase.Domains.IsPeriodic` (`AnalysisBase/Spec/Domains/Torus.lean`).
  - `PDEBase.HamiltonJacobi.IsStaticViscositySolution`, `isStaticViscositySolution_of_contDiffOn`, and `staticViscositySolution_eq_zero_of_differentiableAt` (`StaticViscosity.lean`).
  - `AnalysisBase.Convex.frechetSuperdiff`, `frechetSubdiff`, and `frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient` (`FrechetDifferentials.lean`).
  - `AnalysisBase.Sobolev.interval_sobolev_continuous_representative` (`IntervalWeakDerivative.lean`), combined with Mathlib's `LipschitzWith.integral_lineDeriv_mul_eq`, to establish the 1D Lipschitz FTC `∫_a^b deriv v = v b - v a` for Proposition 4.44.

## New Definitions (Require Owner Approval)

All new definitions live in `lean/PDEBase/HamiltonJacobi/CorrectorExamples.lean` (never under `Spec/`):
1. `PDEBase.HamiltonJacobi.correctorPotentialCos`
2. `PDEBase.HamiltonJacobi.correctorEx2V1`
3. `PDEBase.HamiltonJacobi.correctorEx2V2`
4. `PDEBase.HamiltonJacobi.correctorEx3V1`
5. `PDEBase.HamiltonJacobi.correctorEx3V2`

## Misprints Found

None found in the referenced passages of `chapter-periodic.tex` or `chapter-almostperiodic.tex`.

## Remaining Work / Uncertainties

None.

## Verification

- `lake build PDEBase.HamiltonJacobi.CorrectorExamples check_axioms`: passed (`Build completed successfully (9058 jobs)`, 0 errors, 0 linter warnings after wrapping lines 1301 and 1303).
- `lake exe check_axioms PDEBase.HamiltonJacobi.CorrectorExamples`: `check_axioms: OK (189 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (23499 declarations in 1066 modules)`, `check_axioms: OK (18786 declarations)`, `coherence: 986 notes, 0 problems`).
