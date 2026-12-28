# Report: FRIEDMAN-STURM-LIOUVILLE-EXPANSION

## Summary

Constructed the Green's function for the regular one-dimensional Sturm–Liouville Dirichlet problem
`-(p u')' + q u = f` on `[0, 1]` (`u(0) = u(1) = 0`, `p ∈ C¹`, `p ≥ α > 0`, `q ∈ C([0, 1])`,
`q ≥ 0`) and proved Friedman's Theorem 6.9.2, Corollary 6.9.3, and Corollary 6.9.4 (printed p. 241):

- `lean/PDEBase/Elliptic/IntervalGreenKernel.lean`:
  - `sturmLiouvilleGreenKernel`: explicit Green's function `G(x, y)` constructed from two classical
    homogeneous solutions `v₀, v₁` and their constant nonzero Wronskian `W₀`.
  - `sturmLiouvilleGreenKernel_symm`: symmetry `G(x, y) = G(y, x)`.
  - `sturmLiouvilleGreenKernel_continuousOn`: joint continuity of `G` on `[0, 1] × [0, 1]`.
  - `sturmLiouvilleGreenKernel_solves`: for every `f` continuous on `[0, 1]`,
    `u(x) = ∫_0^1 G(x, y) f(y) dy` extends to a `C²` solution of `-(p u')' + q u = f` with
    `u(0) = u(1) = 0`.
  - `sturmLiouvilleGreenKernel_reproduces`: every `u ∈ C²` with `u(0) = u(1) = 0` satisfies
    `u(x) = ∫_0^1 G(x, y) (L u)(y) dy` on `[0, 1]`.
- `lean/PDEBase/Elliptic/IntervalEigenfunctionExpansion.lean`:
  - `sturmLiouville_eigenfunction_expansion` (**Theorem 6.9.2**, p. 241): existence of real nonzero
    eigenvalues `lam : ℕ → ℝ` (`|lam m| ≤ |lam (m + 1)|`) and orthonormal `C²` Dirichlet
    eigenfunctions `φ : ℕ → ℝ → ℝ` such that every `u ∈ C²` with `u(0) = u(1) = 0` expands uniformly
    and absolutely on `[0, 1]` as `u(x) = ∑' m, c_m φ_m(x)` (`c_m = ∫_0^1 u φ_m`).
  - `sturmLiouville_eigenfunctions_complete` (**Corollary 6.9.3**, p. 241): completeness of the
    orthonormal eigenfunctions in `L²(0, 1)` (`topologicalClosure (span (range φ)) = ⊤`).
  - `sturmLiouville_infinite_eigenvalues` (**Corollary 6.9.4**, p. 241): the set of distinct
    eigenvalues is infinite.
- `docs/proposals/FRIEDMAN-STURM-LIOUVILLE-EXPANSION.md`: proposed vault notes, exact Lean
  signatures, and discussion of Friedman's full `n`-th order generality vs. the regular second-order
  Dirichlet case.

## Library and Mathlib Reuse

- Reused `PDEBase.Elliptic.interval_sturm_liouville_dirichlet_classical_regularity` from
  `IntervalSturmLiouville.lean` to construct `v₀, v₁` and establish uniqueness.
- Reused `AnalysisBase.FunctionalAnalysis.hilbertSchmidt_expansion_continuous` and
  `hilbertSchmidtOperator_coeFn_ae` from `HilbertSchmidtExpansion.lean` / `HilbertSchmidtKernel.lean`.
- Reused `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` from Mathlib for completeness in
  `L²(0, 1)`.

## New Definitions (require owner approval)

- `PDEBase.Elliptic.sturmLiouvilleGreenKernel` (`lean/PDEBase/Elliptic/IntervalGreenKernel.lean`).
  No new public definitions were introduced in `IntervalEigenfunctionExpansion.lean`.

## Verification

- `lake build PDEBase.Elliptic.IntervalGreenKernel PDEBase.Elliptic.IntervalEigenfunctionExpansion check_axioms`:
  `Build completed successfully (9059 jobs).`
- `lake exe check_axioms PDEBase.Elliptic.IntervalGreenKernel PDEBase.Elliptic.IntervalEigenfunctionExpansion`:
  `check_axioms: OK (282 declarations)`
- `python3 tools/mfg.py check`:
  - `check_replay: OK (11284 declarations in 471 modules), in 87 s`
  - `check_axioms: OK (10445 declarations)`
  - `coherence: 482 notes, 0 problems`
  - Exit code 0 (pre-existing LaTeX failure on unrelated
    `book/PDEBase/Elliptic/Interval-Dirichlet-Comparison.tex` reported as non-fatal warning).
