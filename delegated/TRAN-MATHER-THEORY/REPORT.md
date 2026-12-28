# TRAN-MATHER-THEORY Report

## Summary of proved targets

All 8 weak-KAM-dependent target theorems requested in `delegated/TRAN-MATHER-THEORY/TASK.md` have been proved in `lean/PDEBase/Control/MatherMeasures.lean` (with exact signatures matching `Challenges/PDEBase/Control/MatherMeasures.lean` and all 418 existing lines/declarations preserved unchanged):

1. `isLeast_integral_flowInvariant` (Theorem 7.9, `Mather-Minimization-Flow-Invariant`)
2. `isCalibrated_matherSet` (Lemma 7.12, `Mather-Set-Calibrated`)
3. `matherSet_subset_energyLevel` (Lemma 7.13, `Mather-Set-Energy-Level`)
4. `eq_of_eqOn_projectedMatherSet` (Theorem 7.14, `Projected-Mather-Set-Uniqueness`)
5. `secondDifference_le_projectedMatherSet` (Theorem 7.15, `Projected-Mather-Set-Second-Difference`)
6. `lipschitzGraph_projectedMatherSet` (Theorem 7.16, `Lipschitz-Graph-Theorem`)
7. `isLeast_integral_closedMeasure` (Theorem 7.18, `Mather-Minimization-Closed-Measures`)
8. `projectedMatherSet_subset_projectedAubrySet` (Theorem 7.45, `Projected-Mather-Subset-Aubry`)

As instructed by `TASK.md` (blocked by `TRAN-LEM-7-20-CONSTANT`), the remaining two targets are left out:
- `isMatherMeasure_of_closed_minimizing` (Theorem 7.19)
- `closed_minimizing_lipschitzGraph` (Theorem 7.21)

## New helper files and public declarations

All proof development was split into eight helper modules under `lean/PDEBase/Control/`:

- `lean/PDEBase/Control/MatherTimeAverages.lean`:
  - `PDEBase.Control.torusPhaseProj_isOpenQuotientMap`
  - `PDEBase.Control.continuous_torusLiftFn`
  - `PDEBase.Control.continuous_torusLagrangian`
  - `PDEBase.Control.torusEulerLagrangeFlow_proj`
  - `PDEBase.Control.continuous_torusEulerLagrangeFlow`
  - `PDEBase.Control.torusEulerLagrangeFlow_zero`
  - `PDEBase.Control.torusEulerLagrangeFlow_add`
  - `PDEBase.Control.isFlowInvariant_of_forall_integral_nonneg`
  - `PDEBase.Control.exists_timeAverage_matherMeasure`
- `lean/PDEBase/Control/MatherMinimization.lean`:
  - `PDEBase.Control.neg_le_integral_of_isFlowInvariant`
  - `PDEBase.Control.isLeast_integral_flowInvariant_aux`
  - `PDEBase.Control.integral_eq_neg_of_isMatherMeasure`
  - `PDEBase.Control.isMatherMeasure_of_integral_eq_neg`
- `lean/PDEBase/Control/MatherCalibration.lean`:
  - `PDEBase.Control.isCalibrated_matherSet_aux`
  - `PDEBase.Control.differentiableAt_and_gradient_eq_DvL_of_mem_matherSet`
  - `PDEBase.Control.matherSet_subset_energyLevel_aux`
- `lean/PDEBase/Control/MatherUniquenessSet.lean`:
  - `PDEBase.Control.eq_of_eqOn_projectedMatherSet_aux`
- `lean/PDEBase/Control/MatherSecondDifference.lean`:
  - `PDEBase.Control.exists_uniform_lipschitz_cellSolution`
  - `PDEBase.Control.exists_speed_bound_matherSet`
  - `PDEBase.Control.fderiv_uncurry_L`
  - `PDEBase.Control.exists_taylor_bound_L`
  - `PDEBase.Control.secondDifference_le_projectedMatherSet_aux`
- `lean/PDEBase/Control/MatherLipschitzGraph.lean`:
  - `PDEBase.Control.lipschitzGraph_projectedMatherSet_aux`
- `lean/PDEBase/Control/MatherRelaxed.lean`:
  - `PDEBase.Control.neg_le_integral_of_isClosedMeasure`
- `lean/PDEBase/Control/MatherAubry.lean`:
  - `PDEBase.Control.projectedMatherSet_subset_projectedAubrySet_aux`

## Library and Mathlib reuse

- Existing PDEBase/AnalysisBase machinery: `exists_backward_characteristic`, `minimizer_speed_bound_torus`, `existsUnique_eulerLagrangeCurve`, `eulerLagrangeFlow_eq`, `eulerLagrangeFlow_add`, `eulerLagrangeFlow_zero`, `eulerLagrangeFlow_periodic`, `hasDerivAt_momentumCurve`, `energy_const_of_hasDerivAt`, `coercive_hamOfTonelli`, `velOfMom_DvL'`, `action_inequality_Icc`, `differentiableAt_of_isCalibratedOn`, `isCalibratedOn_Icc_of_exact`, `mem_projectedAubrySet_iff_loops`, `exists_curve_of_mem_loop`, `mem_loop_of_curve`, `IsActionCurve.sub_le`, `IsActionCurve.add_lattice`, `IsActionCurve.actionOf_add_lattice`, `exists_loop_of_curve_add_segment`, `actionOf_segment_le`, `exists_bound_L_ball`, `IsPeriodicCoerciveHamiltonian.exists_lipschitz_of_subsolution`, `IsPeriodicCoerciveHamiltonian.exists_smooth_periodic_subsolution`, `isStaticViscositySubsolution_tfae_action_inequality`, `norm_gradient_le_of_lipschitzWith`, `isCellSolution_zero_iff`, `staticViscositySolution_eq_zero_of_differentiableAt`, `effectiveHamiltonian_eq_of_isCellConstant`, `projectedAubrySet_nonempty_compact_aux`, `torusQuotient_isOpenQuotientMap`.
- Mathlib machinery: Prokhorov compactness / tight sets of probability measures (`ProbabilityMeasure.isTightMeasureSet_iff_isTightMeasureSet`), `MeasurePreserving.conservative` and `Conservative.ae_frequently_mem_of_mem_nhds`, `Convex.norm_image_sub_le_of_norm_fderiv_le`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, and Fubini (`MeasureTheory.integral_integral_swap`).

## Deviations and misprint readings

- **Step 1 (`MatherTimeAverages.lean`, Theorem 7.9 / 7.14):** Filled three steps left implicit in the book: proved that backward characteristics from `exists_backward_characteristic` minimize action on every compact subinterval of `(-∞, 0]`, giving a uniform speed bound via `minimizer_speed_bound_torus` and extension to global Euler–Lagrange curves on `ℝ`; extracted narrow cluster points via Prokhorov's theorem on `𝕋ⁿ × B̄(0, R₀)`; and extended invariance from `t ≥ 0` to all `t ∈ ℝ` via the flow group law.
- **Step 9 (`MatherAubry.lean`, Theorem 7.45, `TRAN-THM-7-45-ALPHA-LIMIT`):** Replaced the book's `α`-limit-point step with Poincaré recurrence on `(𝕋ⁿ × ℝⁿ, μ)` under the time-1 flow `torusEulerLagrangeFlow L 1` for each Mather measure `μ`. Every recurrent point in `spt μ` closes an arbitrarily near-periodic calibrated forward orbit into a loop of duration `m + τ > 1` and action `< ε` using `exists_loop_of_curve_add_segment`, placing `x` in `projectedAubrySetByLoops L c 1 = projectedAubrySet (hamOfTonelli L) c`, and passing to `matherSetTorus L` via compactness/closedness of `torusQuotient n '' projectedAubrySet (hamOfTonelli L) c`.
- **Misprints (already recorded in `paper_registry/misprints/Tran2021.md`):** Followed row 76 in `MatherSecondDifference.lean` (`γ(s) ± (1 + s) h` on `[-1, 0]` rather than `γ(s) ± (1 - s) h`) and row 77 in `MatherLipschitzGraph.lean` (`h ∈ ℝⁿ` rather than `𝕋ⁿ`).

## Verification

All checks ran cleanly in `~/WorkLocal/lean4mfg/delegated/TRAN-MATHER-THEORY` after final edits:

- `python3 tools/mfg.py fix` -> `Nothing to fix.` (exit 0)
- `python3 tools/mfg.py with-slot --purpose 'final build' -- lake build PDEBase.Control.MatherMeasures check_axioms` -> `Build completed successfully (9202 jobs).` (exit 0; zero errors, zero warnings on edited/added files apart from repo-wide `imports Mathlib` notice)
- `lake exe check_axioms` on the solution module and all eight helper modules (8 helper `.olean`s unchanged since the full 9-module pass, `PDEBase.Control.MatherMeasures` re-checked directly after its final edit):
  - `PDEBase.Control.MatherMeasures`: `check_axioms: OK (2211 declarations)`
  - `PDEBase.Control.MatherTimeAverages`: `check_axioms: OK (1811 declarations)`
  - `PDEBase.Control.MatherMinimization`: `check_axioms: OK (1817 declarations)`
  - `PDEBase.Control.MatherCalibration`: `check_axioms: OK (2129 declarations)`
  - `PDEBase.Control.MatherUniquenessSet`: `check_axioms: OK (1819 declarations)`
  - `PDEBase.Control.MatherSecondDifference`: `check_axioms: OK (2142 declarations)`
  - `PDEBase.Control.MatherLipschitzGraph`: `check_axioms: OK (2146 declarations)`
  - `PDEBase.Control.MatherRelaxed`: `check_axioms: OK (1842 declarations)`
  - `PDEBase.Control.MatherAubry`: `check_axioms: OK (2134 declarations)`
- `python3 tools/mfg.py preflight` -> `Pre-flight: no problems found. This doesn't compile anything: mfg.py check does.` (exit 0, 0 warnings)
