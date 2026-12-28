# Report: TRAN-HOMOGENIZATION-CAUCHY

## Summary

Formalized Theorem 4.7 (`Homogenization`, `chapter-periodic.tex`, statement lines 430-447, proof
lines 561-646) of Tran, items 1 and 2, in
`lean/PDEBase/HamiltonJacobi/PeriodicHomogenization.lean`. No `sorry`; `#print axioms` of every
public theorem shows only `propext`, `Classical.choice`, `Quot.sound`. `mfg.py check` was not run
(the landing runs every gate); the file was compiled with `lean` through the slot.

Files: the Lean file, `docs/proposals/TRAN-HOMOGENIZATION-CAUCHY.md`, this report.

## Stated and proved (namespace `PDEBase.HamiltonJacobi`)

1. `isViscositySubsolution_of_oscillating`: the subsolution half of item 1, in the book's Evans
   perturbed-test-function argument, with the doubled variable `y`. Hypotheses on `H` are
   continuity and periodicity only; for each `p` a Lipschitz periodic supersolution of the cell
   problem at constant `c p` is assumed.
2. `isViscositySupersolution_of_oscillating`: the other half, by negation (the book says "similar").
   The negated Hamiltonian is not coercive, hence the weaker hypotheses in 1.
3. `isViscositySolution_homogenization_limit`: item 1 with `c = effectiveHamiltonian hH`.
   Time set `I` is any open set (`I = (0, inf)` for the book).
4. `effective_solution_unique`: uniqueness for `u_t + Hbar(Du) = 0` among solutions bounded and
   Lipschitz on strips, from `viscositySolution_unique` and `lipschitzWith_effectiveHamiltonian`.
5. `homogenization_cauchy`: item 2. Compactness by Arzela-Ascoli on `[0,N] x B(0,N)` with a
   diagonal argument (`IsCompact.tendsto_subseq` on a countable product), item 1 for every
   subsequential limit, uniqueness, then convergence of the whole family along `ε → 0+` uniformly on
   every compact subset of `[0, inf) x R^n` by a subsequence/contradiction argument. The existence
   of the limit is part of the conclusion.

## Existing material used

`IsPeriodicCoerciveHamiltonian`, `exists_lipschitz_cell_solution`, `effectiveHamiltonian`,
`lipschitzWith_effectiveHamiltonian`, `exists_isLocalMax_subseq_tendsto_of_strictLocalMax_spacetime`,
`mem_frechetSubdiff_iff_exists_contDiff_isLocalMin`, `isStaticViscositySupersolution_neg_iff`,
`uniformContinuousOn_of_periodic_fst`, `viscositySolution_unique`, Mathlib's
`BoundedContinuousFunction.arzela_ascoli`. The private `isViscositySupersolution_iff_neg` of
`ViscosityStability.lean` is restated.

## Deviations and notes

- The book's parameter `η` is fixed to `1`. The minimizer `y` of the doubled problem satisfies
  `|y - x/ε| ≤ ε Lip(v)` for any `η`, so `η → 0` is not needed. The doubling and the test function
  are the book's otherwise. Following the book, the cell function `v` is only Lipschitz, so the
  test function in `y` is `-|y - z|²/ε` touching `v` from below (via Theorem 1.8 in the library).
- To use the stability lemma, the argument is run for `u^ε - W_ε(x/ε)` with
  `W_ε(z) = min_y (ε v(y) + |y - z|²)`, which is continuous and `O(ε)`.
- Item 2 takes bounds and equi-Lipschitz estimates of `u^ε` on strips as hypotheses instead of the
  book's appeal to Theorem 1.36 (as TASK.md says). The hypotheses on `u₀` (bounded, Lipschitz) are in
  the statement but are implied by those on `u^ε` at `t = 0`.
- `Du` is the library's linear functional read as a vector through `toDual.symm`.
- Convergence is stated as uniform convergence on compact sets along `𝓝[>] 0`.
- No misprints found.

## New definitions (owner approval)

One private `def BddLipOnStrips` (and private abbreviations `Eu`, `KK`). No public definitions.

## Doubts

None about the statements. Heartbeat limits: the file compiles with default `maxHeartbeats`
(a loop caused by a `let` in the test function was removed by making it opaque).
