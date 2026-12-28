# Report: `TRAN-ALMOST-PERIODIC-CELL`

Source: Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-almostperiodic.tex`:
- Standing assumptions `H AP periodic` and `H AP coercive` (lines 105–113) and Example 5.4
  (lines 115–123)
- Proposition 5.5 (`pro: AP osc`, statement lines 167–175, proof lines 178–229)
- Theorem 5.7 (`thm: AP H bar`, statement lines 238–245, proof lines 248–275)
- Definition 5.8 (lines 277–296)
- Theorem 5.13 (`thm: AP formula H bar 1`, statement lines 523–537, proof lines 539–560)
- Corollary 5.14 (`cor: AP bound H bar`, statement lines 566–574, proof lines 577–584)

---

## 1. What was stated and proved

Eight note proposals with exact signatures were written in
`docs/proposals/TRAN-ALMOST-PERIODIC-CELL.md`, and all 29 public declarations were implemented
and proved (with zero `sorry`) across three new modules in `namespace PDEBase.HamiltonJacobi`,
without importing `CellProblem.lean` or `CellProblemExistence.lean`:

1. **`lean/PDEBase/HamiltonJacobi/AlmostPeriodicDiscounted.lean`** (687 lines, 11 public
   declarations):
   - **Standing assumptions & Example 5.4** (lines 105–123):
     `IsAlmostPeriodicCoerciveHamiltonian` (`structure`),
     `IsAlmostPeriodicCoerciveHamiltonian.exists_bound`,
     `IsAlmostPeriodicCoerciveHamiltonian.uniformContinuousOn_ball`,
     `IsAlmostPeriodicCoerciveHamiltonian.isCoerciveStaticHamiltonian_scaled`,
     `IsAlmostPeriodicCoerciveHamiltonian.exists_subseq_translate_close`,
     `example_quasiperiodic_isAlmostPeriodicCoerciveHamiltonian`.
   - **Uniform discounted bounds & existence** (lines 160–163, 187–194):
     `IsAlmostPeriodicCoerciveHamiltonian.exists_discounted_bounds`,
     `IsAlmostPeriodicCoerciveHamiltonian.exists_discounted_solution`.
   - **Translation stability & Proposition 5.5** (`pro: AP osc`, lines 167–229):
     `IsAlmostPeriodicCoerciveHamiltonian.discounted_translate_bound`,
     `IsAlmostPeriodicCoerciveHamiltonian.discounted_osc_small`,
     `IsAlmostPeriodicCoerciveHamiltonian.tendsto_discounted_osc`.

2. **`lean/PDEBase/HamiltonJacobi/AlmostPeriodicCell.lean`** (372 lines, 13 public declarations):
   - **Approximate correctors, cell constants, and coercivity/comparison lemmas**:
     `IsAlmostPeriodicApproxCorrector`, `IsAlmostPeriodicCellConstant`,
     `IsAlmostPeriodicCoerciveHamiltonian.exists_lipschitz_of_subsolution`,
     `IsAlmostPeriodicCoerciveHamiltonian.comparison_of_lt`,
     `IsAlmostPeriodicCoerciveHamiltonian.le_of_subsolution_supersolution`.
   - **Theorem 5.7** (`thm: AP H bar`, lines 238–275):
     `IsAlmostPeriodicCoerciveHamiltonian.exists_isAlmostPeriodicCellConstant`,
     `isAlmostPeriodicCellConstant_unique`,
     `IsAlmostPeriodicCoerciveHamiltonian.existsUnique_isAlmostPeriodicCellConstant`.
   - **Definition 5.8 and sublinearity remark** (lines 277–296):
     `almostPeriodicEffectiveHamiltonian`,
     `isAlmostPeriodicCellConstant_almostPeriodicEffectiveHamiltonian`,
     `almostPeriodicEffectiveHamiltonian_eq_of_isAlmostPeriodicCellConstant`,
     `IsAlmostPeriodicCoerciveHamiltonian.exists_almostPeriodicApproxCorrector`,
     `tendsto_div_norm_of_isBounded`.

3. **`lean/PDEBase/HamiltonJacobi/AlmostPeriodicEffectiveHamiltonian.lean`** (174 lines, 5 public
   declarations):
   - **Theorem 5.13** (`thm: AP formula H bar 1`, lines 523–560):
     `IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian`,
     `IsAlmostPeriodicCoerciveHamiltonian.isLUB_almostPeriodicEffectiveHamiltonian`,
     `IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian_lipschitz`
     (the `BUC ∩ Lip` variant of lines 532–537).
   - **Corollary 5.14** (`cor: AP bound H bar`, lines 566–584):
     `IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_rough_bounds`,
     `IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_coercive`.

---

## 2. What Mathlib and the library already had

- **`PDEBase.HamiltonJacobi.AlmostPeriodicHamiltonian`**: `IsAlmostPeriodicInSpace`,
  `translateInSpace`, and `example_quasiperiodic_isAlmostPeriodicInSpace`. Together with
  compactness of `closure (Set.range (translateInSpace h))` in
  `(Eu n × closedBall 0 R) →ᵇ ℝ`, these supplied boundedness on vertical strips, uniform
  continuity on balls, sequential compactness of translates at any radius `R > 0`, and Example 5.4.
- **`PDEBase.HamiltonJacobi.PerronStaticUnique`** (and its transitive static viscosity /
  comparison imports): `IsCoerciveStaticHamiltonian`,
  `exists_lipschitz_staticViscositySolution_perron`, `perronStaticSupremum`, and
  `staticViscosity_comparison_of_lipschitz_left` (Remark 1.21 item 3).
- **`AnalysisBase.Convex`**: `IsSupergradient`, `IsSubgradient`, and
  `lipschitzWith_of_forall_isSupergradient_norm_le` (for deriving global Lipschitz bounds from
  subsolutions of coercive Hamiltonians).
- **Existing on `main` (per `TASK.md`)**: Example 5.9 (`example_almostperiodic_linear_correctors`,
  `CorrectorExamples/OneDimUniqueness.lean:447`).
- **Mathlib**: `tendsto_subseq_of_bounded` / `IsCompact.tendsto_subseq`, `IsGLB` / `IsLUB`,
  `Bornology.IsBounded`, `UniformContinuous` / `UniformContinuousOn`, `LipschitzWith`, and
  `Filter.Tendsto`.

Small helper lemmas matching private helpers from the periodic modules (scaling, constant shifts,
translations, supergradient/subgradient norm bounds) were written as `private` helpers in
`AlmostPeriodicDiscounted.lean` and `AlmostPeriodicCell.lean` without modifying existing files or
importing the periodic cell modules.

---

## 3. What is left

Nothing from items 0–7 (both required and optional items, including Theorem 5.13 and Corollary
5.14, are complete and verified). Per `TASK.md`, Theorem 5.10, Theorem 5.11, and 5.15 onward were
not part of this task.

---

## 4. New definitions needing owner approval

All four definitions live in the new `PDEBase.HamiltonJacobi` modules (none under `Spec/` or
`Interface/`):

1. `IsAlmostPeriodicCoerciveHamiltonian` (`lean/PDEBase/HamiltonJacobi/AlmostPeriodicDiscounted.lean`)
2. `IsAlmostPeriodicApproxCorrector` (`lean/PDEBase/HamiltonJacobi/AlmostPeriodicCell.lean`)
3. `IsAlmostPeriodicCellConstant` (`lean/PDEBase/HamiltonJacobi/AlmostPeriodicCell.lean`)
4. `almostPeriodicEffectiveHamiltonian` (`lean/PDEBase/HamiltonJacobi/AlmostPeriodicCell.lean`)

---

## 5. Deviations from the book's proofs and owner-question defaults

Every result follows the book's proof step by step, incorporating the two owner-question defaults:

1. **Proposition 5.5 (`pro: AP osc`) — translate extraction radius (owner question 1):** Rather
   than extracting a diagonal limit `G` on `ℝⁿ × B(0, R)` across all `R` before choosing `R`,
   `discounted_osc_small` first fixes `(C, K)` from `exists_discounted_bounds` and then applies
   `exists_subseq_translate_close` at the single radius `R = ‖p‖ + K + 1` actually used in the
   contradiction step. We also dropped uniform continuity of `v^λ` in the hypotheses of
   `discounted_osc_small` / `tendsto_discounted_osc` (assuming only `Continuous` and
   `Bornology.IsBounded`, a harmless strengthening). We followed the book's contradiction proof
   verbatim rather than substituting a direct quantitative proof via total boundedness of translates
   (total boundedness of `Set.range (translateInSpace h)` could yield a direct non-contradiction
   proof if desired later).
2. **Theorems 5.7 and 5.13 — comparison principle (owner question 2):** Used Remark 1.21 item 3
   (`staticViscosity_comparison_of_lipschitz_left`) in `comparison_of_lt`, supplying the Lipschitz
   bound on bounded continuous subsolutions from coercivity (`exists_lipschitz_of_subsolution`).
   No step required Theorem 1.18's Lipschitz-in-`p` structure hypothesis.
3. **`discounted_translate_bound` signature:** The book writes `η > 0` in line 197, so the
   requested signature includes `(hη : 0 ≤ η)`; in `AlmostPeriodicDiscounted.lean`, a `have _ := hη`
   avoids an unused-variable linter warning while keeping the exact proposed signature (`0 ≤ η`
   already follows from `|H (y + s) q - H y q| ≤ η` when `0 < lam`).

---

## 6. Misprints / notation observations

Checked `chapter-almostperiodic.tex` lines 95–297 and 523–584:

- No mathematical misprints found.
- Minor notation/typographical items (none affecting mathematical meaning):
  - Line 197 (`eq:AP small change of H`): the quantified momentum argument is named `p` alongside
    the fixed parameter `p` (harmless variable shadowing; our Lean formalization uses `q` for the
    quantified momentum variable with `‖q‖ ≤ ‖p‖ + K`).
  - Line 234: "proof by contradiction proof".
  - Line 296: "hence is obvious sublinear".

---

## 7. Verification summary

All checks below ran after the final edit to the `.lean` and proposal files:

- `python3 tools/mfg.py seed-build` — succeeded.
- `python3 tools/mfg.py fix` — `Nothing to fix.`
- `python3 tools/mfg.py preflight` — `Pre-flight: no problems found.`
- Verbatim signature check across `docs/proposals/TRAN-ALMOST-PERIODIC-CELL.md` and the three
  Lean files: all 29 declarations match character for character; all files have line lengths
  ≤ 99 columns and total lengths 687 / 372 / 174 lines; zero `sorry`, zero extra axioms, zero
  metaprogramming.
- `python3 tools/mfg.py with-slot --purpose "Build and axiom-check almost periodic cell modules" -- lake build PDEBase.HamiltonJacobi.AlmostPeriodicDiscounted PDEBase.HamiltonJacobi.AlmostPeriodicCell PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonian check_axioms`
  — `Build completed successfully (9077 jobs)` with zero errors and zero warnings outside the
  repo-wide module notice.
- `lake exe check_axioms`:
  - `PDEBase.HamiltonJacobi.AlmostPeriodicDiscounted`: `check_axioms: OK (392 declarations)`
  - `PDEBase.HamiltonJacobi.AlmostPeriodicCell`: `check_axioms: OK (411 declarations)`
  - `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonian`:
    `check_axioms: OK (418 declarations)`
