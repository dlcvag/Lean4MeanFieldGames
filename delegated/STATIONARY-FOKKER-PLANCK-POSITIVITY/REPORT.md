# Report: `STATIONARY-FOKKER-PLANCK-POSITIVITY`

## Summary

Completed the stationary Fokker–Planck strong positivity dichotomy and periodic uniform lower bounds in `lean/PDEBase/FokkerPlanck/StationaryPositivity.lean` (313 lines, 0 `sorry`) on branch `work/STATIONARY-FOKKER-PLANCK-POSITIVITY`, together with the proof-first proposal `docs/proposals/STATIONARY-FOKKER-PLANCK-POSITIVITY.md`. No edits were made to `bibliography/proposed.bib` because all cited entries (`evansPartialDifferentialEquations2010`, `GilTru`, `GPV`) already exist in `bibliography/mfgv10_nn.bib`.

## What was stated and proved

All 5 public theorems in `namespace PDEBase.FokkerPlanck` (matching `docs/proposals/STATIONARY-FOKKER-PLANCK-POSITIVITY.md` character for character):

1. `stationary_fokker_planck_supersolution_pos_or_zero`: for `ε > 0`, a preconnected open set `U ⊆ ℝ^d`, `m ∈ C²(U)` with `m ≥ 0` on `U`, and `b ∈ C¹(U; ℝ^d)` satisfying `ε Δm - div(m b) ≤ 0` on `U`, proves `(∀ x ∈ U, m x = 0) ∨ (∀ x ∈ U, 0 < m x)`.
2. `stationary_fokker_planck_pos_or_zero_viscosity`: specialization to `U = Set.univ` and the equation `ε Δm - div(m b) = 0` (`ε > 0`), giving `(∀ x, m x = 0) ∨ (∀ x, 0 < m x)`.
3. `stationary_fokker_planck_pos_or_zero`: specialization to `ε = 1` (`Δm - div(m b) = 0`).
4. `stationary_fokker_planck_periodic_pos_lower_bound_viscosity`: for `ε > 0`, `m ∈ C²(ℝ^d)` nonnegative, `AnalysisBase.Domains.IsPeriodic m`, `b ∈ C¹(ℝ^d; ℝ^d)`, `ε Δm - div(m b) = 0`, and `∃ x₀, m x₀ ≠ 0`, proves `∃ δ > 0, ∀ x, δ ≤ m x`.
5. `stationary_fokker_planck_periodic_pos_lower_bound_of_integral_pos`: same conclusion replacing `∃ x₀, m x₀ ≠ 0` by `0 < ∫ x in AnalysisBase.Domains.euclideanCell d, m x` (covering probability densities `∫ m = 1`).

## Generalizations, sign condition, and necessary hypotheses

- **Handling the `0 ≤ c` sign condition in `PDEBase.Interface.StrongMaximum`:**
  Expanding `div(m b) = (div b) m + b · ∇m` yields
  `Δm + (-ε⁻¹ b) · ∇m ≤ (ε⁻¹ div b) m` from `ε Δm - div(m b) ≤ 0` (`ε > 0`).
  `PDEBase.Elliptic.strong_minimum_principle_laplacian_drift_mass` requires `0 ≤ c` pointwise on `U`. Because `0 ≤ m` on `U`, replacing `ε⁻¹ div b` by `c₊ := max (ε⁻¹ div b) 0 ≥ 0` preserves the inequality `(ε⁻¹ div b) m ≤ c₊ m` everywhere on `U` while keeping `c₊` continuous (hence locally bounded above) from `b ∈ C¹(U; ℝ^d)`. Applying the strong minimum principle at any zero `a ∈ U` (`m a = 0`, `IsMinOn m U a`, `m a ≤ 0`) directly yields `m ≡ 0` on `U`.
- **Generalizations beyond periodic equality on `ℝ^d`:**
  - `stationary_fokker_planck_supersolution_pos_or_zero` holds for supersolutions `≤ 0` on arbitrary open preconnected subsets `U ⊆ ℝ^d` (`d : ℕ`, including `d = 0`).
  - Periodicity of `m` and `b` is not needed for the dichotomy (`0 ≡ m` or `m > 0` everywhere), because `b ∈ C¹` already implies local boundedness of `b` and `div b`, and `isPreconnected_univ` propagates a zero globally across `ℝ^d`. Periodic solutions are handled directly as a special case.
- **Where periodicity is genuinely needed:**
  `AnalysisBase.Domains.IsPeriodic m` is needed in `stationary_fokker_planck_periodic_pos_lower_bound_viscosity` and `_of_integral_pos` to attain a positive global minimum via compactness of the closed unit cell `[0, 1]^d`. Without periodicity of `m`, `m(x) = exp(-‖x‖² / 2)` and `b(x) = -x` satisfy `Δm - div(m b) = 0`, `m > 0`, and `inf m = 0`. Periodicity of `b` is not needed and was not assumed.

## Reuse of Mathlib, TauCeti, and existing library code

- **Interface to TauCeti:** Reused `PDEBase.Elliptic.strong_minimum_principle_laplacian_drift_mass` from `PDEBase.Interface.StrongMaximum` (Evans §6.4.2 Theorem 4, p. 350).
- **Library helpers reused:** `PDEBase.laplacian_eq_sum_fderiv_euclidean` (`PDEBase.EuclideanLaplacian`), `AnalysisBase.Domains.CellCalculus.isCompact_closedCell`, and `AnalysisBase.Domains.{IsPeriodic, partialDeriv, euclideanCell}` (`TorusModel`). Matched the operator/type conventions of `PDEBase.FokkerPlanck.fokker_planck_nonneg` (`ClassicalBasics.lean`).
- **Existing stationary Fokker–Planck results:** `MFG.StationaryExistence.stationary_fokker_planck_nonneg` (`CongestionDensityBounds.lean`, GPV Lemma 7.2) proves nonnegativity (`0 ≤ m`) for `m - Δm - div(b m) = 1` via adjoint duality; no strict positivity or strong-minimum-principle dichotomy existed in `PDEBase.FokkerPlanck` or `MFG`.

## New definitions and remaining work

- **New public definitions:** None (zero `def`/`structure`/`abbrev` added; all helper lemmas are `private`).
- **Remaining results / uncertainties:** None.

## Verification results

- Proposal signature and note-name check (`docs/proposals/STATIONARY-FOKKER-PLANCK-POSITIVITY.md` vs `lean/PDEBase/FokkerPlanck/StationaryPositivity.lean` and `vault/`):
  - `Lean public declarations: 5`, `Proposal code blocks: 5`, `Missing: []`, `Extra: []`, `Mismatched: []`, `Proposed notes: 5, duplicate names: False, vault collisions: []`, `PROPOSAL_VERIFICATION: ALL PASSED`.
- `python3 tools/mfg.py preflight`:
  - Exit code `0`, `Pre-flight: no problems found.` (0 warnings, 313 lines).
- `python3 tools/mfg.py with-slot --light --purpose "Verify StationaryPositivity and check_axioms" -- sh -c 'lake build PDEBase.FokkerPlanck.StationaryPositivity check_axioms && lake exe check_axioms PDEBase.FokkerPlanck.StationaryPositivity'`:
  - Exit code `0`, `Build completed successfully (9184 jobs).`, zero warnings on `StationaryPositivity.lean` (other than the global `imports Mathlib` module-system notice), and `check_axioms: OK (119 declarations)`.
