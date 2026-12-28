# Report: TRAN-CELL-PROBLEM

## Summary
Existence half of Theorem 4.3 (`chapter-periodic.tex`, lines 249-252, 262-325) and Definition 4.4.
Files: `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean`,
`docs/proposals/TRAN-CELL-PROBLEM.md`, this report. Nothing left out, no `sorry`.

## Proved (namespace `PDEBase.HamiltonJacobi`)
1. `isStaticViscositySupersolution_of_tendstoLocallyUniformly` (no supersolution version existed;
   proved by reflection `u -> -u` from the subsolution theorem, via `isStaticViscositySubsolution_neg_iff`).
2. `IsPeriodicCoerciveHamiltonian.exists_discounted_solution`: constants `C0`, `K` independent of
   `lam`; for each `lam > 0` a continuous periodic `K`-Lipschitz solution of `lam v + H(y,p+Dv) = 0`
   with `|lam v| <= C0`.
3. `IsPeriodicCoerciveHamiltonian.exists_lipschitz_cell_solution` (existence, with `v 0 = 0`),
   `exists_isCellConstant`, `existsUnique_isCellConstant` (Theorem 4.3 as `∃!`).
4. New definition `effectiveHamiltonian hH p` (needs owner approval), with
   `isCellConstant_effectiveHamiltonian` and `effectiveHamiltonian_eq_of_isCellConstant`.

## How lam was handled
`G(y,q) = H(y,p+q)/lam` is shown to satisfy `IsCoerciveStaticHamiltonian` (bounded and uniformly
continuous on `R^n x B(0,R)` via periodicity and compactness of the unit cube; coercive). The
equations `lam v + H = 0` and `v + G = 0` are identified (`solution_scale_iff`). Existence and
uniqueness (among bounded continuous solutions) come from `PerronStatic*`; periodicity from uniqueness
applied to translates `v(. + k)`. The bound `|lam v| <= C0` is `staticViscosity_abs_le_sup_zero`;
the Lipschitz constant `R + |p|` (R from coercivity at `C0 + 1`) is proved directly from supergradients,
hence independent of `lam`.

## Compactness
Arzela-Ascoli on the cube `[0,1]^n` (`BoundedContinuousFunction.arzela_ascoli`, subsequence by
`IsCompact.tendsto_subseq` on the pair `(w_j|cube, a_j)`), lifted to uniform convergence on `R^n`
by periodicity; the limit is shown periodic, `K`-Lipschitz, `v 0 = 0` by pointwise limits. The
limit step uses `lam_j = 1/(j+1)` and the stability theorems with `err_k = lam B + |a_k - c|`.

## Deviations from the book
- Torus replaced by periodic functions on `R^n` (as in `CellProblem.lean`).
- Uniqueness of the discounted solution is used internally but not stated publicly.
- Misprint row 28: normalization `v 0 = 0`, as instructed. No new misprints found.

## Verification
`lake build PDEBase.HamiltonJacobi.CellProblemExistence check_axioms` passed;
`lake exe check_axioms PDEBase.HamiltonJacobi.CellProblemExistence`: OK (427 declarations).
`mfg.py check` not run, as instructed. Only style-linter warnings remain.

## Doubts
None about the statements. `exists_lipschitz_cell_solution` has `K` existentially quantified.
