# Report: TRAN-CELL-CONSTANT

## Summary

Formalized the uniqueness half of Theorem 4.3 and the constant of Definition 4.4 of Tran,
*Hamilton-Jacobi Equations* (`chapter-periodic.tex`, lines 249-259, proof lines 326-344).
Files: `lean/PDEBase/HamiltonJacobi/CellProblem.lean`, `docs/proposals/TRAN-CELL-CONSTANT.md`,
this report. No `sorry`; the module builds.

## Stated and proved (namespace `PDEBase.HamiltonJacobi`)

1. `isCellConstant_unique`: if `H` is continuous, periodic, uniformly coercive
   (`IsPeriodicCoerciveHamiltonian`) and `c₁`, `c₂` are both cell constants at `p`, then `c₁ = c₂`.
2. `IsPeriodicCoerciveHamiltonian.comparison`: for `c₁ < c₂`, a bounded continuous subsolution of
   level `c₁` is below a bounded Lipschitz supersolution of level `c₂`. This is the book's
   `δ w + H = (c₁+c₂)/2` comparison, divided by `δ` and fed to
   `staticViscosity_comparison_of_lipschitz_right`.
3. `IsPeriodicCoerciveHamiltonian.exists_lipschitz_of_subsolution`: the "Lemma 1.32" step;
   coercivity puts supergradients in a ball, then `lipschitzWith_of_forall_isSupergradient_norm_le`.
4. `IsPeriodicCoerciveHamiltonian.uniformContinuousOn_ball` (from
   `uniformContinuousOn_of_periodic_fst`): the uniform-continuity hypothesis of the comparison.
5. `isBounded_range_of_periodic`: continuous periodic functions are bounded.

## Already available

`AnalysisBase.Domains.IsPeriodic` (invariance under integer translations) is used as is.
`uniformContinuous_of_periodic` exists in `AnalysisBase.BoundedVariation.HalfMollifierUniform`
but is for a function of one variable and needs a heavy import, so a two-variable version
(`uniformContinuousOn_of_periodic_fst`) was proved here by the same cube argument. No library lemma
for boundedness of periodic functions was found.

## Left out

Existence (first half of Theorem 4.3) is another packet. Nothing else.

## New definitions (need the owner's approval)

* `IsPeriodicCoerciveHamiltonian H`: continuity of `uncurry H`, integer-translation periodicity in
  the first variable, and `∀ M, ∃ R, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` (the literal uniform limit; avoids
  the junk-valued `⨅` of `IsCoerciveStaticHamiltonian`).
* `IsCellSolution H p c v`: `IsStaticViscositySolution univ (fun y _ q => H y (p+q) - c) v`.
* `IsCellConstant H p c`: exists `v` continuous, `IsPeriodic`, with `IsCellSolution H p c v`.

## Deviations from the book

* The book asks for a Lipschitz solution on the torus in Definition 4.4; the definition here asks
  only continuous periodic (as the uniqueness proof in the book does). Lipschitz follows
  (item 3), so the readings agree.
* Instead of invoking Lemma 1.32 for `u + H = 0`, the Lipschitz bound is proved directly for the
  cell equation (as TASK.md directed); `v₁ + C` is shown to be a subsolution by transferring
  supergradients, which is the book's "also a solution".
* The book's final step "v₁ + C ≤ v₂ for all C" is used with the single choice
  `C = v₂ 0 - v₁ 0 + 1`.

## Misprints / doubts

None found. The book's "c₁ < c₂ ⇒ H(y,p+Dv₁) = c₁ < c₂ = ..." display is pointwise only in the
viscosity sense; the formalization uses the correct sub/supersolution inequalities.
