# Report: `TRAN-BOUNDARY-VISCOSITY`

## Summary

Formalized Definition E.1, the state-constraint, Dirichlet, and Neumann boundary viscosity problems, the equivalence between the `n = 1` Euclidean definition and its 1D `deriv` form, and Examples E.2, E.4, and E.6 from Appendix E (`appendix-boundary-value.tex`) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, in `lean/PDEBase/HamiltonJacobi/BoundaryViscosity.lean` (namespace `PDEBase.HamiltonJacobi`), and documented all proposals in `docs/proposals/TRAN-BOUNDARY-VISCOSITY.md`.

### Results stated and proved

1. **Definition E.1 and specializations** (`appendix-boundary-value.tex`, lines 35–58, 76–90, 155–171, 239–256):
   - General `n`-dimensional predicates on `EuclideanSpace ℝ (Fin n)` using `gradient φ x₀` and globally `C¹` test functions (`ContDiff ℝ 1 φ`), with continuity of `u` kept outside the predicates: `IsBoundaryViscositySubsolution`, `IsBoundaryViscositySupersolution`, `IsBoundaryViscositySolution`, `IsStateConstraintViscositySolution`, `IsDirichletViscositySolution`, `IsNeumannViscositySolution`.
   - One-dimensional counterparts on `ℝ` using `deriv φ x₀`: `IsBoundaryViscositySubsolution1D`, `IsBoundaryViscositySupersolution1D`, `IsBoundaryViscositySolution1D`, `IsStateConstraintViscositySolution1D`, `IsDirichletViscositySolution1D`, `IsNeumannViscositySolution1D`.
   - `isBoundaryViscositySolution_one_iff`: exact equivalence between the `n = 1` Euclidean definition and the 1D `deriv` definition.
2. **Example E.2** (`appendix-boundary-value.tex`, lines 92–128):
   - `example_E2_zero_solves_interior`: `v ≡ 0` solves `v + |v' - 1| - 1 = 0` in `(-1, 1)`.
   - `example_E2_zero_not_stateConstraint`: `v ≡ 0` fails the state-constraint supersolution condition at `x₀ = 1` (tested by `φ(x) = x - 1`).
   - `example_E2_exp_isStateConstraint`: `u(x) = exp (x - 1)` is a state-constraint viscosity solution on `(-1, 1)`, verifying interior points and both boundary endpoints `1` and `-1`.
3. **Example E.4** (`appendix-boundary-value.tex`, lines 174–201):
   - `example_E4_no_classical_solution`: no function continuous on `[0, 1]` and differentiable on `(0, 1)` satisfies `u' - 1 = 0` on `(0, 1)` and `u(0) = u(1) = 0` (by Mean Value Theorem).
   - `example_E4_id_isDirichletViscositySolution`: `u(x) = x` is a Dirichlet viscosity solution on `(0, 1)` with zero boundary datum.
4. **Example E.6** (`appendix-boundary-value.tex`, lines 259–290):
   - `example_E6_deriv_one_ne_zero`: `deriv (fun x => x + Real.exp (-x)) 1 ≠ 0`.
   - `example_E6_isNeumannViscositySolution`: `u(x) = x + exp (-x)` is a Neumann viscosity solution of `u + u' - x - 1 = 0` on `(0, 1)` with outer normal `γ(x) = 2x - 1` (`γ(0) = -1`, `γ(1) = 1`) and zero Neumann datum.

### New definitions awaiting owner approval

All in `PDEBase.HamiltonJacobi` (`lean/PDEBase/HamiltonJacobi/BoundaryViscosity.lean`):
- `IsBoundaryViscositySubsolution`, `IsBoundaryViscositySupersolution`, `IsBoundaryViscositySolution`
- `IsStateConstraintViscositySolution`, `IsDirichletViscositySolution`, `IsNeumannViscositySolution`
- `IsBoundaryViscositySubsolution1D`, `IsBoundaryViscositySupersolution1D`, `IsBoundaryViscositySolution1D`
- `IsStateConstraintViscositySolution1D`, `IsDirichletViscositySolution1D`, `IsNeumannViscositySolution1D`

### Notes / What was left out

- Left out the optional interior equivalence lemma with `StaticViscosity.lean` (since converting a local interior max to a strict global max on `closure U` requires a cutoff construction beyond a few lines, as anticipated in `TASK.md`).
- No misprints found in Appendix E (Definition E.1, Examples E.2, E.4, E.6). Note that in Example E.6, using the outward normal `γ(0) = -1`, `γ(1) = 1` (as specified at lines 246–251 of `appendix-boundary-value.tex`) is essential for the subsolution/supersolution signs at `x₀ = 0`.

## Verification

- `lake build PDEBase.HamiltonJacobi.BoundaryViscosity check_axioms`: succeeded with 0 errors and 0 style warnings.
- `lake exe check_axioms PDEBase.HamiltonJacobi.BoundaryViscosity`:
  `check_axioms: OK (42 declarations)`
- `python3 tools/mfg.py check`: exited 0:
  - `check_replay: OK (22677 declarations in 1027 modules), in 214 s`
  - `check_axioms: OK (17964 declarations)`
  - `coherence: 986 notes, 0 problems`
