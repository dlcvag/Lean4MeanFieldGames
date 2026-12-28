# Report: `HOPF-LAX-SOLUTION-CONTRACT`

## Notes written

- `vault/PDEBase/HamiltonJacobi/Hopf-Lax-Solves-Hamilton-Jacobi.md` — theorem note for `PDEBase.HamiltonJacobi.hopfLax_solves_hamiltonJacobi` (Evans §3.3.2, Theorem 5, printed p. 127).
- `vault/PDEBase/HamiltonJacobi/Hopf-Lax-Ae-Solution.md` — theorem note for `PDEBase.HamiltonJacobi.hopfLax_ae_solution` (Evans §3.3.2, Theorem 6, printed p. 128).

Both notes omit the `challenge` field because both target theorems are blocked from having a challenge file (see below), and both link to `[[Fenchel-Conjugate]]` for `AnalysisBase.Convex.conjugate`. Neither note has a `task` field or generated sections.

## Challenges written and blocking definitions

No challenge files (`Challenges/PDEBase/HamiltonJacobi/HopfLaxSolution.lean` or `.json`) were created, and no challenge modules were built.

Both target declarations (`hopfLax_solves_hamiltonJacobi` and `hopfLax_ae_solution`) reference two project definitions that live outside `Spec/` and `Interface/`:

- `PDEBase.HamiltonJacobi.hopfLax` — defined in `lean/PDEBase/HamiltonJacobi/HopfLax.lean` (line 45)
- `PDEBase.HamiltonJacobi.Superlinear` — defined in `lean/PDEBase/HamiltonJacobi/HopfLax.lean` (line 49)

(`AnalysisBase.Convex.conjugate` is not blocking: it is defined in `lean/AnalysisBase/Spec/Convex/Basic.lean`.)

Because challenges may import only `Mathlib`, `Spec/`, and `Interface/`, and definitions may not be moved or copied in this task, both theorems were left out of the challenge and no empty challenge files were created. Once `hopfLax` and `Superlinear` (and `hopfLaxInf`, which `hopfLax` calls) are moved into a `PDEBase.Spec.*` module, `Challenges/PDEBase/HamiltonJacobi/HopfLaxSolution.lean` and `.json` can be added and linked from both notes.

## Additional proved public theorems in `HopfLaxSolution.lean` without note names in `TASK.md`

`lean/PDEBase/HamiltonJacobi/HopfLaxSolution.lean` also proves several public theorems corresponding to named results in Evans §3.3.2 that were not listed in `TASK.md` (no notes were created for them):

- `PDEBase.HamiltonJacobi.convexOn_conjugate_of_superlinear` (Evans §3.3.2, Theorem 3(i), convexity) — suggested note name: `Conjugate-Convex-Of-Superlinear`
- `PDEBase.HamiltonJacobi.superlinear_conjugate` (Evans §3.3.2, Theorem 3(i), superlinearity) — suggested note name: `Conjugate-Superlinear`
- `PDEBase.HamiltonJacobi.biconjugate_eq_of_superlinear` (Evans §3.3.2, Theorem 3(ii), biconjugation) — suggested note name: `Biconjugate-Of-Superlinear`
- `PDEBase.HamiltonJacobi.hopfLaxInf_attained` (Evans §3.3.2, Theorem 4 exercise, p. 124, attainment of the Hopf–Lax minimum) — suggested note name: `Hopf-Lax-Attainment`
- `PDEBase.HamiltonJacobi.hopfLax_hasFDerivAt_conjugate` (Lagrangian-form version of Evans §3.3.2, Theorem 5) — suggested note name: `Hopf-Lax-HasFDerivAt-Conjugate`

(`exists_conjugate_maximizer` and `conjugate_coe_toReal_of_superlinear` are also public in the file, functioning as supporting lemmas for the convex duality section.)

## Validation

- Ran read-only Python validation via `tools/project.py` (`load_notes`, `load_challenges`, `bibliography_keys`) and `tools/book.py` (`check_statement`, `fragment`).
- Both notes parsed cleanly, `evansPartialDifferentialEquations2010` resolved in `bibliography/mfgv10_nn.bib`, `[[Fenchel-Conjugate]]` resolved to an existing note, `check_statement` returned `[]` for both notes, and `book.fragment` rendered valid LaTeX for both.
- No Lean build was run because no challenge file could be created.

## Vacuity, falsity, and source fidelity

Neither theorem appears vacuous or false:

- **Real-valued conjugate**: `(conjugate (fun w => (H w : EReal)) (innerSL ℝ q)).toReal` is never `EReal.toReal`'s junk value `0`, because `conjugate_coe_toReal_of_superlinear` proves the supremum is attained and finite everywhere under `ConvexOn ℝ univ H` and `Superlinear H`.
- **Hopf–Lax infimum**: `hopfLax` evaluates `ciInf` only for `0 < t`; since `L` is convex and superlinear and `g` is Lipschitz, `hopfLaxInf_attained` proves the infimum is bounded below and attained, so `ciInf` never returns its junk value `0`.
- **No bare `fderiv` / `deriv`**: Both theorems use `HasFDerivAt` with `(innerSL ℝ p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)`.
- **Almost-everywhere quantification**: In `hopfLax_ae_solution`, `volume` is the product Lebesgue measure (`IsAddHaarMeasure`) on `EuclideanSpace ℝ (Fin n) × ℝ`, and `{z | 0 < z.2}` is open with infinite positive measure, so `∀ᵐ z ∂volume, 0 < z.2 → ...` is genuinely almost everywhere on $\mathbb{R}^n \times (0, \infty)$.
- **Differences from Evans**:
  1. Smoothness of $H$ (carried over from §3.3.1 on p. 123) is omitted, strictly strengthening the results to all convex superlinear Hamiltonians.
  2. `{n : ℕ}` allows $n = 0$ (whereas Evans assumes $n \ge 1$). For $n = 0$, `comap norm atTop` is `⊥` so `Superlinear H` holds vacuously, but both conclusions remain genuinely true for $u(0, t) = g(0) - t H(0)$.
  3. `hopfLax` extends $u$ by $g(x)$ for $t \le 0$; this does not affect Fréchet differentiability at $t > 0$ or Lipschitz continuity on `{z | 0 ≤ z.2}`.

## Uncertainties

None.
