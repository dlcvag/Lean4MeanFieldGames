# Report: `HOPF-LAX-VALUE-FUNCTION-CONTRACT`

## Notes and challenges written

- **Notes written** (in `vault/PDEBase/HamiltonJacobi/`, without `challenge` or `task` fields):
  - `vault/PDEBase/HamiltonJacobi/Hopf-Lax-Minimizer-Exists.md` for `PDEBase.HamiltonJacobi.hopfLax_isLeast`
  - `vault/PDEBase/HamiltonJacobi/Hopf-Lax-Value-Function.md` for `PDEBase.HamiltonJacobi.hopfLax_value_function`
- **Challenges written:** None. Neither `Challenges/PDEBase/HamiltonJacobi/HopfLaxValue.lean` nor `Challenges/PDEBase/HamiltonJacobi/HopfLaxValue.json` was created, because every public theorem in `lean/PDEBase/HamiltonJacobi/HopfLaxValue.lean` depends on project definitions outside `Spec/` and `Interface/`, and empty challenge files are not permitted.

## Results left out of the challenge and blocking definitions

Both headline theorems in `lean/PDEBase/HamiltonJacobi/HopfLaxValue.lean` were left out of the challenge because their signatures reference two project definitions declared outside `Spec/` and `Interface/`:

- `PDEBase.HamiltonJacobi.hopfLax` (defined in `lean/PDEBase/HamiltonJacobi/HopfLax.lean`, line 45, using `hopfLaxInf` on line 40)
- `PDEBase.HamiltonJacobi.Superlinear` (defined in `lean/PDEBase/HamiltonJacobi/HopfLax.lean`, line 49)

Neither definition currently has a vault note either, so both are explained inline in the `## Statement` sections of the two notes and no broken `[[...]]` links were introduced. Once `hopfLax` (and `hopfLaxInf`) and `Superlinear` are moved into a `Spec/` module and given definition notes, `Challenges/PDEBase/HamiltonJacobi/HopfLaxValue.lean` and `.json` can be added with both targets and `[[...]]` links can be added to the statements.

## Headline results without a note name

None. All other declarations in `lean/PDEBase/HamiltonJacobi/HopfLaxValue.lean` (`intervalIntegrable_lagrangian_derivWithin`, `jensen_action_lower_bound`, `straightLine_action`) are `private` helper theorems, and the module introduces no new definitions.

## Challenge modules built and validation run

- **Lean challenge builds:** None (no challenge file was created).
- **Python validation:** Ran read-only validation using `tools/project.py` (`load_notes`, `load_challenges`, `bibliography_keys`) and `tools/book.py` (`check_statement`, `fragment`). Both notes loaded cleanly, the bibliography key `evansPartialDifferentialEquations2010` is valid, `check_statement` reported zero issues for both notes, and `book.fragment` produced valid LaTeX for both.

## Vacuity, fidelity, and source comparison

Neither theorem is vacuous or false; both faithfully formalize L. C. Evans, *Partial Differential Equations*, 2nd ed., §3.3.2, Theorem 4, equations (17) and (21), printed pp. 123–124 (PDF pp. 139–140), with the following minor differences from the source:

1. **Regularity of $L$:** Evans's standing assumptions in §3.3.2 (p. 122) assume $L$ is smooth; Lean assumes only `ConvexOn ℝ Set.univ L` and `Superlinear L`, which is strictly weaker (convexity on $\mathbb{R}^n$ already implies continuity).
2. **Dimension $n = 0$:** Lean quantifies over `{n : ℕ}`, allowing $n = 0$ whereas Evans works in $\mathbb{R}^n$ with $n \ge 1$. For $n = 0$, `EuclideanSpace ℝ (Fin 0)` is a singleton and `Superlinear L` holds vacuously because `comap norm atTop = ⊥`, while both conclusions remain trivially true. For $n \ge 1$, the hypotheses are non-vacuously satisfied (e.g., $L(q) = \tfrac{1}{2}|q|^2$, $g \equiv 0$).
3. **No junk values:**
   - In `Superlinear`, division by `‖q‖` at `q = 0` does not affect the filter limit `comap norm atTop`, which eventually enforces `‖q‖ > 0`.
   - Since `0 < t`, `t⁻¹` is a genuine reciprocal, `hopfLax L g x t = hopfLaxInf L g x t`, and `Set.Icc 0 t` has `UniqueDiffOn`, so `derivWithin w (Set.Icc 0 t) s` is a genuine derivative on `[0, t]` (not a default `0`).
   - `hopfLax_isLeast` asserts `IsLeast`, ruling out the default `0` of `iInf` on `ℝ`.
   - `hopfLax_value_function` explicitly proves `IntervalIntegrable` for every `w` with `ContDiffOn ℝ 1 w (Set.Icc 0 t)` (ruling out the non-integrable default `0` of `∫`) and proves `IsLeast` alongside the `sInf` equality (ruling out the empty/unbounded default `0` of `sInf` on `ℝ`).

## Uncertainties

None on the mathematical statements or contract rules. Note that `vault/PDEBase/HamiltonJacobi/` did not previously exist in this clone and was created to hold the two notes in accordance with `book/structure.toml` (`folder = "HamiltonJacobi"` under `PDEBase`).
