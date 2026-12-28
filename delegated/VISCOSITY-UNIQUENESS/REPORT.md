# Report: VISCOSITY-UNIQUENESS

## Summary

Both results from Evans, *Partial Differential Equations*, 2nd ed. (2010), Section 10.2 (printed pp. 586–590; PDF offset `+11`, PDF pp. 597–601) have been stated, proposed in `docs/proposals/VISCOSITY-UNIQUENESS.md`, and proved in Lean with no `sorry`, no new axioms, and no metaprogramming.

## Stated and Proved

1. **`lean/PDEBase/HamiltonJacobi/ViscosityTerminal.lean`** (namespace `PDEBase.HamiltonJacobi`, Evans §10.2, Lemma, printed pp. 586–587):
   - `viscositySubsolution_terminal_max`: extends the viscosity subsolution inequality on `(0, T) × ℝ^d` to local maxima of `u - φ` relative to `(0, T] × ℝ^d` (including `t₀ = T`) for `φ ∈ C^1(ℝ × ℝ^d)`, when `u` is continuous on `(0, T] × ℝ^d` and `H₀` is continuous.
   - `viscositySupersolution_terminal_min`: extends the viscosity supersolution inequality on `(0, T) × ℝ^d` to local minima of `u - φ` relative to `(0, T] × ℝ^d` (including `t₀ = T`), proved by negation reduction to `viscositySubsolution_terminal_max`.
   - `viscositySolution_terminal_extrema`: combined terminal-time lemma for `IsViscositySolution`.

2. **`lean/PDEBase/HamiltonJacobi/ViscosityUniqueness.lean`** (namespace `PDEBase.HamiltonJacobi`, Evans §10.2, Theorem 1, printed pp. 587–590):
   - `viscosity_comparison`: comparison principle for bounded, uniformly continuous viscosity subsolutions and supersolutions on `[0, T] × ℝ^d` under the two Lipschitz conditions of Evans §10.2 (3) (`|H₀ p x - H₀ q x| ≤ C ‖p - q‖` and `|H₀ p x - H₀ p y| ≤ C ‖x - y‖ (1 + ‖p‖)`), proved by Crandall–Lions doubling of variables with radial localization `-ε (‖x‖^2 + ‖y‖^2)` and application of `ViscosityTerminal`.
   - `viscositySolution_unique`: uniqueness of bounded, uniformly continuous viscosity solutions of `∂_t u + H₀(D_x u, x) = 0` on `(0, T] × ℝ^d` with `u(0, x) = g(x)`, deduced from `viscosity_comparison`.

3. **`docs/proposals/VISCOSITY-UNIQUENESS.md`**:
   - Proposed note names (`Viscosity-Terminal-Extrema`, `Viscosity-Comparison-Principle`, `Viscosity-Uniqueness`), readable statements, exact Lean signatures, and fidelity notes.

## What Mathlib and the Library Already Had

- `lean/PDEBase/HamiltonJacobi/ViscosityBasics.lean` already defined `IsViscositySubsolution`, `IsViscositySupersolution`, and `IsViscositySolution` on `I × ℝ^d` with `C^1` test functions and continuous linear functional gradients. Both new modules build directly on these definitions.
- Neither Mathlib nor `lean/` contained the terminal-time extrema lemma or the doubling-of-variables comparison/uniqueness theorem for viscosity solutions of Hamilton–Jacobi equations.

## New Definitions

None. All declarations use the existing definitions from `PDEBase.HamiltonJacobi.ViscosityBasics` and Mathlib (`Bornology.IsBounded`, `UniformContinuousOn`, `IsLocalMaxOn`, `IsLocalMinOn`, `ContDiff`, `fderiv`).

## What Is Left

Nothing. Both target results from Section 10.2 (the Lemma and Theorem 1, plus the comparison principle) are completely proved with no extra hypotheses (such as Lipschitz regularity of `u`, `v`).

## Verification

- `lake build PDEBase.HamiltonJacobi.ViscosityTerminal PDEBase.HamiltonJacobi.ViscosityUniqueness check_axioms`: passed with zero errors and zero linter warnings.
- `lake exe check_axioms PDEBase.HamiltonJacobi.ViscosityTerminal`: `check_axioms: OK (43 declarations)`.
- `lake exe check_axioms PDEBase.HamiltonJacobi.ViscosityUniqueness`: `check_axioms: OK (53 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11222 declarations in 471 modules)`, `check_axioms: OK (10383 declarations)`, `coherence: 462 notes, 0 problems`). Note: `mfg.py check` reported a pre-existing LaTeX failure in `book/PDEBase/Elliptic/Interval-Dirichlet-Comparison.tex` (unrelated to this task) and still exited 0.

## Uncertainties

None.
