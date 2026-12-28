# Report: TRAN-STATIC-VISCOSITY

## Summary

Formalized Definition 1.9 (`viscos_sup_sub`, `chapter1-HJ.tex`, lines 475–486) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* — static viscosity subsolutions,
supersolutions, and solutions of `F(x, u(x), Du(x)) = 0` on `Ω ⊆ ℝⁿ` via Fréchet super- and
subdifferentials — together with the classical-solution and differentiability-point consistency
theorems, in `lean/PDEBase/HamiltonJacobi/StaticViscosity.lean`.

## New definitions needing owner approval

Three new definitions are introduced in `lean/PDEBase/HamiltonJacobi/StaticViscosity.lean` (and
documented with design choices and alternatives in `docs/proposals/TRAN-STATIC-VISCOSITY.md`):

1. `PDEBase.HamiltonJacobi.IsStaticViscositySubsolution`
2. `PDEBase.HamiltonJacobi.IsStaticViscositySupersolution`
3. `PDEBase.HamiltonJacobi.IsStaticViscositySolution`

Key design choices (see `docs/proposals/TRAN-STATIC-VISCOSITY.md` for full rationale and
alternatives):
- **Continuity outside the predicate**: Tran's Definition 1.9 states the definition for `u ∈ C(Ω)`.
  Following `PDEBase.HamiltonJacobi.ViscosityBasics`, continuity of `u` is kept outside the
  predicates so they apply directly to semicontinuous / discontinuous viscosity solutions (Perron's
  method, half-relaxed limits) and `ContinuousOn u Ω` is passed separately when needed.
- **Gradient space `EuclideanSpace ℝ (Fin n)`**: `F` takes `(x, r, p)` with
  `p : EuclideanSpace ℝ (Fin n)` (matching `AnalysisBase.Convex.frechetSuperdiff` /
  `frechetSubdiff` and `gradient`), rather than continuous linear functionals `→L[ℝ] ℝ`.
- **General `Ω : Set (EuclideanSpace ℝ (Fin n))`**: `Ω` is an arbitrary set in the definition,
  with `IsOpen Ω` required only in the `ContDiffOn ℝ 1 u Ω` consistency theorems.

## Theorems proved

All in `lean/PDEBase/HamiltonJacobi/StaticViscosity.lean`:
- `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_of_contDiffOn`
- `PDEBase.HamiltonJacobi.isStaticViscositySupersolution_of_contDiffOn`
- `PDEBase.HamiltonJacobi.isStaticViscositySolution_of_contDiffOn`
- `PDEBase.HamiltonJacobi.staticViscositySubsolution_le_zero_of_differentiableAt`
- `PDEBase.HamiltonJacobi.staticViscositySupersolution_nonneg_of_differentiableAt`
- `PDEBase.HamiltonJacobi.staticViscositySolution_eq_zero_of_differentiableAt`

## Library and Mathlib search

- Checked `lean/PDEBase/HamiltonJacobi/ViscosityBasics.lean` (defines time-dependent viscosity
  solutions using `→L[ℝ] ℝ` and leaves continuity outside the predicates).
- Checked `lean/AnalysisBase/Convex/FrechetDifferentials.lean` (provides `frechetSuperdiff`,
  `frechetSubdiff`, and `frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient`, which is used
  directly for all six consistency proofs).
- No static viscosity solution definitions exist in Mathlib or elsewhere in `lean/`.

## Source misprints

None observed in `chapter1-HJ.tex`, lines 475–486.

## Files written

- `lean/PDEBase/HamiltonJacobi/StaticViscosity.lean`
- `docs/proposals/TRAN-STATIC-VISCOSITY.md`
- `delegated/TRAN-STATIC-VISCOSITY/REPORT.md`

## Verification

- `lake build PDEBase.HamiltonJacobi.StaticViscosity` (via `mfg.py with-slot`): succeeded with no
  warnings (besides the repository-wide `import Mathlib` module-system notice) and no `sorry`.
- `lake exe check_axioms PDEBase.HamiltonJacobi.StaticViscosity`: `check_axioms: OK (44 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (17061 declarations in 726 modules)`,
  `check_axioms: OK (13460 declarations)`, `coherence: 986 notes, 0 problems`; pre-existing
  non-fatal `status_edition` LaTeX warning on an unrelated file).
