# Report: TRAN-METRIC-SUBSOLUTIONS

## Summary

Formalized the non-Perron parts of Section 2.6 (`chapter2-HJ.tex`, lines 1461–1681) of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*: admissible subsolution levels
and `μ_*`, the uniform Lipschitz bound `C_μ` for global subsolutions, Remark 2.40 (punctured-space
subsolutions are global), Definition 2.44 / Corollary 2.41 (`m_μ(x, y)` and `m_μ(x)`), the
properties of `x ↦ m_μ(x, y)`, and Theorem 2.45(ii) (triangle inequality).

Files written:
- `lean/PDEBase/HamiltonJacobi/MetricSubsolutions.lean`
- `docs/proposals/TRAN-METRIC-SUBSOLUTIONS.md`
- `delegated/TRAN-METRIC-SUBSOLUTIONS/REPORT.md`

## What was stated and proved

All declarations live in `PDEBase.HamiltonJacobi`
(`lean/PDEBase/HamiltonJacobi/MetricSubsolutions.lean`):

1. **Definitions**: `globalLipschitzSubsolutions`, `admissibleSubsolutionLevels`,
   `criticalSubsolutionLevel`, `metricSubsolution`, `maximalSubsolution`.
2. **Item 1 (`chapter2-HJ.tex`, lines 1480–1484)**:
   - `admissibleSubsolutionLevels_upperClosed`
   - `admissibleSubsolutionLevels_nonempty`
   - `admissibleSubsolutionLevels_bddBelow`
3. **Item 2 (Theorem 2.39 proof, lines 1504–1512)**:
   - `lipschitzWith_of_isStaticViscositySubsolution_sub`: every continuous static viscosity
     subsolution of `H(x, Du) - μ ≤ 0` on `ℝⁿ` is `C_μ`-Lipschitz whenever
     `∀ x p, H x p ≤ μ → ‖p‖ ≤ C_μ`.
4. **Item 3 (Remark 2.40, lines 1524–1533)**:
   - `isStaticViscositySubsolution_of_punctured` (for `0 < n`): a Lipschitz static viscosity
     subsolution on `ℝⁿ \ {y}` is a global static viscosity subsolution on `ℝⁿ`.
5. **Item 4 (Definition 2.44 & Corollary 2.41, lines 1485–1491, 1536–1543, 1621–1627)**:
   - `metricSubsolution_bddAbove`: finiteness of the supremum defining `m_μ(x, y)`.
   - `metricSubsolution_eq_sSup_punctured` (for `0 < n`): equality with the punctured-space
     supremum of Definition 2.38 / Corollary 2.41.
6. **Item 5 (Theorem 2.39 & Corollary 2.41, lines 1514–1518, 1542)**:
   - `metricSubsolution_self`: `m_μ(y, y) = 0`.
   - `metricSubsolution_lipschitzWith`: `LipschitzWith C_μ (fun x => m_μ(x, y))`.
   - `metricSubsolution_le_mul_dist`: `m_μ(x, y) ≤ C_μ * dist x y`.
   - `metricSubsolution_isStaticViscositySubsolution`: `x ↦ m_μ(x, y)` is a global static
     viscosity subsolution on `ℝⁿ`.
7. **Item 6 (Theorem 2.45(ii), lines 1648–1681)**:
   - `metricSubsolution_triangle`: `m_μ(x, z) ≤ m_μ(x, y) + m_μ(y, z)`.

## What Mathlib or the library already had

- Static viscosity definitions and consistency at points of differentiability:
  `PDEBase.HamiltonJacobi.StaticViscosity`.
- Supremum of static viscosity subsolutions (Lemma 1.29):
  `PDEBase.HamiltonJacobi.StaticSupremum` (`isStaticViscositySubsolution_sSup`).
- Coercivity assumption `\eqref{con:H-coercive}` and sublevel momentum bound:
  `PDEBase.HamiltonJacobi.StaticLipschitz` (`IsCoerciveStaticHamiltonian`,
  `IsCoerciveStaticHamiltonian.exists_norm_le_of_le`).
- Theorem 2.32 (a.e. characterization of Lipschitz subsolutions for convex `H`):
  `PDEBase.HamiltonJacobi.ConvexSubsolutions` (`isStaticViscositySubsolution_iff_ae_of_convex`).
- Lemma 1.33 (supergradient norm bound implies global Lipschitz):
  `AnalysisBase.Convex.SupergradientLipschitz`
  (`lipschitzWith_of_forall_isSupergradient_norm_le`).

## What is left and why

- **Attainment of `μ_*`:** As noted in `TASK.md`, the book assumes `μ_*` itself admits a
  Lipschitz subsolution without proving it. Proving attainment requires a diagonal Arzelà–Ascoli
  extraction on exhausting closed balls `closedBall 0 R` together with locally uniform stability;
  as instructed, we stated every result for any `μ ∈ admissibleSubsolutionLevels H` and omitted
  attainment of `μ_*`.
- **Excluded items:** Theorem 2.39 and Theorem 2.45(i) (that `m_μ(·, y)` is a viscosity solution
  on `ℝⁿ \ {y}`), Example 2.42, Proposition 2.43, and representation formulas were explicitly
  excluded by `TASK.md`.

## New definitions needing owner approval

All in `lean/PDEBase/HamiltonJacobi/MetricSubsolutions.lean`, namespace `PDEBase.HamiltonJacobi`:
- `globalLipschitzSubsolutions`
- `admissibleSubsolutionLevels`
- `criticalSubsolutionLevel`
- `metricSubsolution`
- `maximalSubsolution`

## Faithfulness to the book's proof and edge cases

- Every item follows Tran's argument in `chapter2-HJ.tex`, lines 1480–1681.
- **Dimension `0 < n` in Remark 2.40 and Corollary 2.41:** When `n = 0`, `ℝ⁰ \ {y} = ∅`, so any
  function is vacuously a subsolution on `ℝ⁰ \ {y}` even when `μ < H 0 0` (where no global
  subsolution exists). Adding `hn : 0 < n` ensures `volume ({y} : Set (EuclideanSpace ℝ (Fin n))) = 0`,
  making Remark 2.40 and Corollary 2.41 true and non-vacuous.

## Misprints and open questions

- No new misprints were found in `chapter2-HJ.tex`, lines 1461–1681 (beyond the already-recorded
  gap that attainment of `μ_*` is assumed without proof, and duplicate labels `eq:metric pb` /
  `eq: triangle ineq` in row 16 of `paper_registry/misprints/Tran2021.md`).

## Verification

- `lake build PDEBase.HamiltonJacobi.MetricSubsolutions check_axioms`: passed (no warnings beyond
  the standard Mathlib `module` import notice).
- `lake exe check_axioms PDEBase.HamiltonJacobi.MetricSubsolutions`:
  `check_axioms: OK (231 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (23492 declarations in 1060 modules)`,
  `check_axioms: OK (18779 declarations)`, `coherence: 986 notes, 0 problems`).
