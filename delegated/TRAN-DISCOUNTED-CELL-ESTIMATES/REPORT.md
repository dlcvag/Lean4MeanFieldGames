# Report: `TRAN-DISCOUNTED-CELL-ESTIMATES`

Formalization of Lemma 4.38 (`lem: estimates for discount E-p`) and the discounted cell solution `v^λ(y, p)` from Section 4.7 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-periodic.tex`, lines 2431–2455, proof lines 2458–2488).

**Files created (only the three allowed files):**
- `docs/proposals/TRAN-DISCOUNTED-CELL-ESTIMATES.md`
- `lean/PDEBase/HamiltonJacobi/DiscountedCellEstimates.lean`
- `delegated/TRAN-DISCOUNTED-CELL-ESTIMATES/REPORT.md`

---

## 1. What was stated and proved

All three deliverables (Lemma 4.38 (i), Lemma 4.38 (ii), and the optional uniqueness / `discountedCellSolution` API) were stated in `docs/proposals/TRAN-DISCOUNTED-CELL-ESTIMATES.md` and proved in `lean/PDEBase/HamiltonJacobi/DiscountedCellEstimates.lean` (545 lines, 11 public declarations):

1. `IsPeriodicCoerciveHamiltonian.discounted_lipschitz_in_p` (proposed note: `Discounted-Cell-Lipschitz-In-P`): Lemma 4.38 (i), proving `lam * |wp y - wq y| ≤ C * ‖p - q‖` for all `lam > 0`, `p, q, y ∈ ℝⁿ`, and any bounded continuous discounted solutions `wp, wq` at `p, q`, with the Lipschitz constant `C` of `H`.
2. `IsPeriodicCoerciveHamiltonian.exists_discounted_rate_uniform` (proposed note: `Discounted-Cell-Rate-Uniform`): Lemma 4.38 (ii), proving that for every `R` there is `K ≥ 0` (independent of `p ∈ B̄(0, R)`, `lam > 0`, `w`, `y`) such that `|lam * w y + effectiveHamiltonian hH p| ≤ K * lam` for every bounded continuous discounted solution `w` at `p`.
3. `IsPeriodicCoerciveHamiltonian.existsUnique_discounted_solution` (proposed note: `Discounted-Cell-Unique`): `∃!` for bounded continuous viscosity solutions of `λ v + H(y, p + Dv) = 0` in `ℝⁿ` (`lam > 0`).
4. `discountedCellSolution` (proposed note: `Discounted-Cell-Solution`): chosen unique solution when `0 < lam` (and `0` otherwise), together with:
   - `continuous_discountedCellSolution`
   - `isBounded_range_discountedCellSolution`
   - `isStaticViscositySolution_discountedCellSolution`
   - `eq_discountedCellSolution`
   - `isPeriodic_discountedCellSolution`
5. Corollaries specialized to `discountedCellSolution` (proposed note: `Discounted-Cell-Solution-Estimates`):
   - `discountedCellSolution_lipschitz_in_p`
   - `exists_discountedCellSolution_rate_uniform`

---

## 2. What the library already had (not re-proved)

- The "in particular" claim of Lemma 4.38 (i), `|H̄(p) − H̄(q)| ≤ C |p − q|`, is already on `main` as Theorem 4.9 (c), `IsPeriodicCoerciveHamiltonian.lipschitzWith_effectiveHamiltonian` (`lean/PDEBase/HamiltonJacobi/EffectiveHamiltonian.lean:420`), with the same `C`-Lipschitz hypothesis on `H` and the same constant `C`.
- Part (ii) for a single `p` is already on `main` as `IsPeriodicCoerciveHamiltonian.exists_discounted_rate` (`EffectiveHamiltonian.lean:205`). Here `exists_discounted_rate_uniform` adds uniformity of the constant `K` over all `p ∈ Metric.closedBall 0 R`.
- Existence of a continuous `ℤⁿ`-periodic Lipschitz discounted solution is already on `main` as `IsPeriodicCoerciveHamiltonian.exists_discounted_solution` (`lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:312`).
- Private helper lemmas from `EffectiveHamiltonian.lean` (`isSupergradient_sub_const`, `isSubgradient_sub_const`, `isBounded_range_sub_const`, `lipschitzWith_sub_const`, `mul_add_le_zero_iff`, `zero_le_mul_add_iff`, `discounted_comparison`, `lipschitz_of_discounted_subsolution`) and `CellProblemExistence.lean` (`exists_cell_norm_bound`, `abs_le_of_periodic_lipschitz`, `isSupergradient_translate`, `isSubgradient_translate`, `isStaticViscositySolution_translate`) were restated privately in `DiscountedCellEstimates.lean`, leaving those files unmodified.

---

## 3. What is left

Nothing from `TASK.md` was left out (items 1, 2, and optional item 3 are all complete).

---

## 4. New definitions needing owner approval

- **`PDEBase.HamiltonJacobi.discountedCellSolution`** (defined in `lean/PDEBase/HamiltonJacobi/DiscountedCellEstimates.lean`, not under `Spec/`): defines the canonical discounted cell solution `v^λ(·, p)` for `0 < lam` via `Classical.choose` on `existsUnique_discounted_solution` (returning `0` if `lam ≤ 0`).

---

## 5. Deviations from the book's proof and alternative without `hLip`

Both parts follow the book's proof step by step, with two minor Lean adaptations noted in the proposal and docstrings:
- **Closed ball in (ii):** Lemma 4.38 (ii) is stated on `Metric.closedBall 0 R` instead of the open ball `B(0, R)`, which is slightly stronger with the same proof (`‖p‖ ≤ R` vs. `‖p‖ < R`).
- **Normalization in Step 4 of (ii):** Instead of normalizing a cell solution `v` by `v - min v` and bounding oscillation by `√n ‖Dv‖_∞`, we normalize by `v₀ = fun z => v z - v 0` and apply `abs_le_of_periodic_lipschitz` with `exists_cell_norm_bound`, which is the same periodicity-and-Lipschitz oscillation bound.
- **Periodicity in the hypothesis:** As in `exists_discounted_rate`, (i) and (ii) quantify over every bounded continuous discounted solution `w` on `ℝⁿ` without requiring a periodicity assumption (since bounded continuous solutions are unique and periodic).
- **Would removing `hLip` from (ii) be a one-line change?** Yes, essentially a one-line change in Step 2: since `Metric.closedBall 0 R` is compact (`isCompact_closedBall`) and `effectiveHamiltonian hH` is continuous (`continuous_effectiveHamiltonian`, already on `main`), replacing `effectiveHamiltonian hH 0 + C * R` with a uniform upper bound `B` from `(isCompact_closedBall (0 : Eu n) R).bddAbove_image hH.continuous_effectiveHamiltonian.continuousOn` (handling empty `R < 0` or using `effectiveHamiltonian_rough_bounds` + `bounded_of_periodic_fst hH R`) removes `hLip` while leaving Steps 1 and 3–5 unchanged. We kept `hLip` to follow the book's proof verbatim.

---

## 6. Misprints

No new misprints were found in `chapter-periodic.tex`, lines 2431–2488.

---

## 7. Uncertainties

- Parameter explicitness/order on `discountedCellSolution hH lam p` and its corollaries follows `(hH) (lam : ℝ) (p)` as specified in `TASK.md`.
- Note for Theorem 4.37: joint continuity of `(y, p) ↦ discountedCellSolution hH lam p y` (needed to attain the maximum of the doubled auxiliary function when `H` is `C`-Lipschitz in `p`) is not part of Lemma 4.38 and is left for Theorem 4.37's packet; it follows directly from `discountedCellSolution_lipschitz_in_p` in `p` combined with continuity in `y`.

---

## 8. Verification

- **Branch:** `work/TRAN-DISCOUNTED-CELL-ESTIMATES`
- **`python3 tools/mfg.py preflight`:** passed cleanly (`Pre-flight: no problems found`).
- **`python3 tools/mfg.py with-slot --light --purpose "Build DiscountedCellEstimates and check_axioms" -- sh -c 'lake build PDEBase.HamiltonJacobi.DiscountedCellEstimates check_axioms && lake exe check_axioms PDEBase.HamiltonJacobi.DiscountedCellEstimates'`:**
  - `Build completed successfully (9087 jobs).` (zero errors; no lint/style warnings on `DiscountedCellEstimates.lean`, only the repo-wide Mathlib `consider adding module` notice).
  - `check_axioms: OK (618 declarations)`.
- **Proposal vs. Lean check:** all 5 Lean blocks (11 declarations) in `docs/proposals/TRAN-DISCOUNTED-CELL-ESTIMATES.md` match `lean/PDEBase/HamiltonJacobi/DiscountedCellEstimates.lean` verbatim byte-for-byte; zero forbidden tokens; 545 lines, max column 100.

---

## 9. What this unlocks

This unlocks **Theorem 4.37** (`thm:CDI rate`, `chapter-periodic.tex`, lines 2386–2408, proof lines 2493–2576), the `O(ε^{1/3})` convergence rate of Capuzzo-Dolcetta and Ishii, which rests on both parts of Lemma 4.38 proved here (both `discounted_lipschitz_in_p` and `exists_discounted_rate_uniform`, and `discountedCellSolution`) together with Theorem 4.7 and existence of the `u^ε` (the separate packet `TRAN-HOMOGENIZATION-EXISTENCE`); that next packet will also need the Lipschitz bounds of `u^ε` and `u` uniform in `ε` (lines 2410–2416), the truncation of `H` for large `|p|` reducing to `eq: Lipschitz in p of H` (lines 2417–2424), joint continuity of `(y, p) ↦ v^λ(y, p)` so that the doubled auxiliary function attains its maximum, and—because the book assumes a strict global maximum "for simplicity" and refers to its source for the rigorous proof with a `-γ|x|²` penalization term (lines 2503–2504)—the next packet will need to supply that rigorous `-γ|x|²` step and explicitly flag that choice as a question for the owner. Once Theorem 4.37 is in place, it in turn unlocks **Theorem 4.40** (`thm:CDI rate improvement`, lines 2618–2629, proof lines 2632–2713), the `O(ε^{1/2})` rate under the Lipschitz-selection hypothesis `eq:Lipschitz selection of cell problems` (lines 2607–2613), which repeats Theorem 4.37's machinery with a cell solution in place of `v^λ` rather than calling Lemma 4.38 directly.
