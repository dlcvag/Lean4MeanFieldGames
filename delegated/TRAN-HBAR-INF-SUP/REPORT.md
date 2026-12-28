# TRAN-HBAR-INF-SUP report

## Stated and proved
Theorem 4.11 (`chapter-periodic.tex`, 742-771) as two theorems in
`lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianFormulas.lean`:
`IsPeriodicCoerciveHamiltonian.isLeast_effectiveHamiltonian` (`IsLeast` of the subsolution levels)
and `IsPeriodicCoerciveHamiltonian.isGreatest_effectiveHamiltonian` (`IsGreatest` of the
supersolution levels), both with value `effectiveHamiltonian hH p`. Signatures in
`docs/proposals/TRAN-HBAR-INF-SUP.md`. Axioms checked by `#print axioms`: propext,
Classical.choice, Quot.sound only.

## Proof
Following the book: membership from the cell solution; the lower/upper bound by contradiction
with a comparison for `δw + H = (c₁+c₂)/2` and shifting by constants.
- Subsolution half: `IsPeriodicCoerciveHamiltonian.comparison` as is (cell solution made Lipschitz
  by `exists_lipschitz_of_subsolution`).
- Supersolution half: the supersolution need not be Lipschitz, so I restated the comparison in a
  private lemma `comparison_of_lipschitz_left` (same proof as `comparison`, ending with
  `staticViscosity_comparison_of_lipschitz_left`, which already exists), with the cell solution
  (shifted) as the Lipschitz subsolution.

## Existing
`comparison`, `exists_lipschitz_of_subsolution`, `isBounded_range_of_periodic`,
`staticViscosity_comparison_of_lipschitz_left` were used unchanged. Nothing in Mathlib needed.

## Not done / deviations / doubts
Nothing left out. No new public definitions. The private restatement duplicates about 50 lines of
`comparison`'s proof (a generalisation of `comparison` in `CellProblem.lean` would remove it; not
allowed to edit that file). No misprints found. Book's `C(𝕋ⁿ)` read as continuous periodic on `ℝⁿ`.

## Build
Compiled with `with-slot ... -- env LEAN_PATH=<main .lake/build/lib/lean : each
.lake/packages/*/.lake/build/lib/lean> lean <file>` (exit 0, no output). `lake build`,
`check_axioms` exe and `mfg.py check` not run (told: landing runs the gates).
