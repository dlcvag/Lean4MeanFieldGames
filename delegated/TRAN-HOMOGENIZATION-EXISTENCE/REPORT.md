# Task Report: `TRAN-HOMOGENIZATION-EXISTENCE`

Date: 11 December 2026  
Branch: `work/TRAN-HOMOGENIZATION-EXISTENCE`

## 1. What Was Stated and Proved

All 7 requested results (8 public theorems, including optional Result 2) are stated in `docs/proposals/TRAN-HOMOGENIZATION-EXISTENCE.md` and proved in full without `sorry`, non-standard axioms, `CauchyLipschitz.lean`, or `viscositySolution_unique`. Every Lean signature matches `docs/proposals/TRAN-HOMOGENIZATION-EXISTENCE.md` byte-for-byte.

### `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTimeExistence.lean` (318 lines)
- **Result 1 (`IsPeriodicCoerciveHamiltonian.exists_unique_tendstoUniformly_effectiveHamiltonian`):** Theorem 4.12 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-periodic.tex`, statement lines 804–819, first proof lines 821–845) with the solution `w` constructed via `cauchy_existence_uniqueness_no_structure`, jointly Lipschitz in space and time, unique among jointly Lipschitz viscosity solutions with zero initial datum (`w (0, ·) = 0`), and satisfying `TendstoUniformly (fun (t : ℝ) (y : Eu n) => w (t, y) / t) (fun _ => -effectiveHamiltonian hH p) atTop`.
- **Result 2 (`IsPeriodicCoerciveHamiltonian.periodic_of_shifted_solution`, optional):** `ℤⁿ`-periodicity in `y` (`w (t, y + k) = w (t, y)` for `k : Fin n → ℤ`, `t ≥ 0`) of any jointly Lipschitz viscosity solution of `w_t + H(y, p + Dw) = 0` with `w(0, ·) = 0`, proved by spatial translation invariance of the equation and `cauchy_unique_of_lipschitz`.

### `lean/PDEBase/HamiltonJacobi/CauchyExistenceLipschitzData.lean` (462 lines)
- **Result 4 (`exists_viscositySolution_cauchy_of_constants`):** Theorem 1.36 existence assembly (`chapter1-HJ.tex`, lines 1814–1869) and Remark 1.37 (lines 1874–1909) with explicit constants `C₀ ≥ 0` and `L ≥ 0` given as hypotheses rather than existentially hidden, using `perronLipSupremum`, `perronLipSupremum_isViscositySubsolution`, `perronLipSupremum_isViscositySupersolution`, `perronLipSupremum_bounds`, and `perronLipSupremum_lipschitz_joint` directly (boundedness of `u₀` is not required).
- **Result 5a (`exists_viscositySolution_cauchy_of_lipschitz_data`):** Extension of Theorem 1.38 (`chapter1-HJ.tex`, line 1919) from `C¹` initial data to bounded `K`-Lipschitz data `u₀` with the same explicit constants `C₀ ≥ 0`, `L ≥ K` independent of approximants.
- **Result 5b (`cauchy_existence_uniqueness_lipschitz_data`):** Full existence and Lipschitz-class uniqueness statement analogous to `cauchy_existence_uniqueness_no_structure` when `u₀` is bounded and `LipschitzWith K u₀`.

### `lean/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.lean` (494 lines)
- **Result 3 (`effective_solution_unique_of_lipschitz`):** Uniqueness in the Lipschitz class on `(0, ∞) × ℝⁿ` for `∂ₜu + H̄(Du) = 0` without any `p`-Lipschitz hypothesis `hLip` on `H` (Theorem 4.7 proof, Step 3, `chapter-periodic.tex`, line 534), via `cauchy_unique_of_lipschitz` and `IsPeriodicCoerciveHamiltonian.continuous_effectiveHamiltonian`.
- **Result 6 (`exists_uniform_lipschitz_solution_oscillating`):** Existence of oscillating viscosity solutions `u^ε` with Lipschitz constants `L, C ≥ 0` quantified before `ε > 0` (`chapter-periodic.tex`, line 482), proved from Result 5a (`exists_viscositySolution_cauchy_of_lipschitz_data`), `bounded_of_periodic_fst`, and `IsPeriodicCoerciveHamiltonian.uniformContinuousOn_ball`.
- **Result 7 (`homogenization_cauchy_of_lipschitz_data`):** Theorem 4.7 (`Homogenization`, `chapter-periodic.tex`, statement lines 430–447, proof lines 477–536 and 561–646) under the book's hypotheses alone (`hH : IsPeriodicCoerciveHamiltonian H`, `u₀` bounded and `K`-Lipschitz, no `hLip`), including both (i) existence of a Lipschitz solution for each `ε > 0` and (ii) uniform convergence on compact subsets of `[0, ∞) × ℝⁿ` for every family `uE ε` of Lipschitz viscosity solutions with initial datum `u₀` (even with `ε`-dependent Lipschitz constants), proved via `cauchy_unique_of_lipschitz`, `isViscositySolution_homogenization_limit`, compact diagonal extraction preserving global Lipschitz constants, and Result 3.

### Proposal Document
- `docs/proposals/TRAN-HOMOGENIZATION-EXISTENCE.md`: Contains the 8 theorem signatures, proposed note names, readable mathematical statements, source references, and Q1–Q3 design rationale.

## 2. What the Library Already Had (Searched and Reused)

Checked via `python3 tools/mfg.py search` and `outline` before writing code. Confirmed none of the 8 target theorems existed previously, and reused the following existing components without editing landed files:
- `PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTime.lean`: `IsPeriodicCoerciveHamiltonian.tendstoUniformly_effectiveHamiltonian` (and pattern for `IsPeriodicCoerciveHamiltonian` shift lemmas).
- `PDEBase/HamiltonJacobi/CauchyExistenceNoStructure.lean`: `cauchy_existence_uniqueness_no_structure`, `cauchy_comparison_of_lipschitz_solutions`, `cauchy_unique_of_lipschitz` (private `bdd_uc_of_lipschitz` was restated privately where needed).
- `PDEBase/HamiltonJacobi/PerronCauchyExistenceFamily.lean`, `PerronCauchyExistenceBump.lean`, and `PerronCauchyExistence.lean`: `perronLipSupremum`, `perronLipSupremum_bounds`, `perronLipSupremum_lipschitz_joint`, `perronLipSupremum_isViscositySubsolution`, `perronLipSupremum_isViscositySupersolution`, and assembly structure of `exists_bounded_uc_viscositySolution_cauchy`.
- `PDEBase/HamiltonJacobi/PeriodicHomogenization.lean`: `isViscositySolution_homogenization_limit` (private strip compactness and diagonal-subsequence helpers `KK`, `exists_subseq_locally_uniform`, `BddLipOnStrips`, `exists_subset_KK`, `exists_subseq_homogenization_limit` were adapted privately so the limit retains global `[0, ∞)` Lipschitz bounds).
- `PDEBase/HamiltonJacobi/CellProblem.lean` & `EffectiveHamiltonian.lean`: `IsPeriodicCoerciveHamiltonian`, `bounded_of_periodic_fst`, `IsPeriodicCoerciveHamiltonian.uniformContinuousOn_ball`, `IsPeriodicCoerciveHamiltonian.continuous_effectiveHamiltonian`.
- `PDEBase/HamiltonJacobi/ViscosityOpen.lean`, `ViscosityStability.lean`, `CauchyLipschitz.lean`: `isViscositySolution_mono`, `isViscositySolution_of_tendstoLocallyUniformly`, and the trivial constant-shift lemma `isViscositySolution_add_const` (no `CauchyLipschitz.lean` a priori estimates or `viscositySolution_unique` were used).
- `AnalysisBase/Lp/BumpKernel.lean` & `AnalysisBase/Sobolev/LipschitzMollification.lean`: `bumpKernel`, `contDiff_mollify_lipschitz`, `lipschitzWith_mollify`, `abs_mollify_sub_le`.
- `PDEBase/HamiltonJacobi/ConvexSubsolutions.lean`: mollification and continuity-from-`uniformContinuousOn_ball` patterns.
- Mathlib: `norm_fderiv_le_of_lipschitz`, `LinearIsometryEquiv.norm_map`.

## 3. What Is Left

None. All 7 results (8 public theorems, including optional Result 2) are complete and verified.

## 4. New Definitions

None. All three files contain only `private abbrev Eu` and `private` helper lemmas in addition to the 8 public theorems.

## 5. Questions for the Owner (Q1–Q3)

- **Q1 (`u₀ ∈ BUC ∩ Lip` extension at `chapter1-HJ.tex:1919`):** Followed the mollification route (`bumpKernel` + Result 4 with uniform `(C₀, L)` + `cauchy_comparison_of_lipschitz_solutions` + `isViscositySolution_of_tendstoLocallyUniformly`). The alternative route—modifying `perronLipSupremum` to treat `u₀ ∓ C₀ t` as viscosity (not classical) barriers for merely Lipschitz `u₀`—would require editing `PerronCauchyExistenceFamily.lean` and `PerronCauchyExistenceBump.lean` (outside allowed files). The approximation proof in `CauchyExistenceLipschitzData.lean` was clean and self-contained (462 lines total including Results 4, 5a, and 5b), so it is well suited without modifying landed Perron files.
- **Q2 (Dropping `hLip` from Theorem 4.7):** `hLip` is dropped in `effective_solution_unique_of_lipschitz` and `homogenization_cauchy_of_lipschitz_data` using `cauchy_unique_of_lipschitz` and `hH.continuous_effectiveHamiltonian`. Existing `homogenization_cauchy` and `effective_solution_unique` in `PeriodicHomogenization.lean` were left untouched.
- **Q3 (Uniqueness class):** Results 1 and 7 quantify uniqueness (and convergence in clause (ii) of Result 7) over viscosity solutions on `Ioi 0` that are jointly Lipschitz in space and time for `t, s ≥ 0`, matching `cauchy_unique_of_lipschitz`. Result 2 recovers `ℤⁿ`-periodicity on `ℝⁿ` so the setting matches Tran's `𝕋ⁿ` statement for Theorem 4.12.

## 6. Departures from the Book's Proof & Misprints

- **Departures:** None in spirit. For `chapter1-HJ.tex:1919`, where the book omits the proof for `BUC ∩ Lip` data, Result 5a supplies the explicit mollification argument (Q1). Result 4 omits the unused boundedness hypothesis on `u₀` (strictly more general). Results 1–2 work on `ℝⁿ` with Lipschitz-class uniqueness rather than quotienting by `ℤⁿ` on `𝕋ⁿ` (Q3). Neither `CauchyLipschitz.lean`'s estimates nor `viscositySolution_unique` was used anywhere.
- **Misprints:** No new misprints found. Known misprints #6 and #26 in `paper_registry/misprints/Tran2021.md` did not interfere with any step.

## 7. What I Am Unsure Of

- `literature/books/Tran2021/` is not present in this clone, so all `.tex` filenames, line numbers, and Theorem/Remark numbers cited in docstrings and `docs/proposals/TRAN-HOMOGENIZATION-EXISTENCE.md` are taken from `TASK.md`.

## 8. Verification Results

Run after final Lean edits on branch `work/TRAN-HOMOGENIZATION-EXISTENCE`:
- `python3 tools/mfg.py preflight` -> `Pre-flight: no problems found.` (exit 0).
- `python3 tools/mfg.py with-slot --purpose "Build TRAN-HOMOGENIZATION-EXISTENCE modules and run check_axioms" -- sh -c 'lake build PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTimeExistence PDEBase.HamiltonJacobi.CauchyExistenceLipschitzData PDEBase.HamiltonJacobi.PeriodicHomogenizationExistence check_axioms && lake exe check_axioms PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTimeExistence PDEBase.HamiltonJacobi.CauchyExistenceLipschitzData PDEBase.HamiltonJacobi.PeriodicHomogenizationExistence'`:
  - `Build completed successfully (9100 jobs).`
  - `check_axioms: OK (706 declarations)`
  - Zero errors and zero per-declaration warnings on the three created files (only the standard `imports Mathlib` module-system notice).
- Python check comparing `docs/proposals/TRAN-HOMOGENIZATION-EXISTENCE.md` against all three Lean files -> `SIGNATURE_AND_POLICY_CHECK_OK` (all 8 theorem signatures matched verbatim, zero extra public declarations, zero lines > 100 columns, zero occurrences of `sorry`, `axiom`, `CauchyLipschitz`, `viscositySolution_unique`, `native_decide`, `implemented_by`, `unsafe`, `extern`).
