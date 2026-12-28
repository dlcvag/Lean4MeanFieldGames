# Report: `TRAN-LAGRANGIAN-PARAMETER`

## Summary

Formalized Definition 2.13 (`chapter2-HJ.tex`, lines 488–493), Theorem 2.16 (`chapter2-HJ.tex`,
lines 520–527), and Lemma 2.20 (`chapter2-HJ.tex`, lines 711–725; proof at lines 728–740) from
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, in
`lean/PDEBase/HamiltonJacobi/LagrangianOfHamiltonian.lean`, together with its proposal in
`docs/proposals/TRAN-LAGRANGIAN-PARAMETER.md`.

## Files Created

- `docs/proposals/TRAN-LAGRANGIAN-PARAMETER.md`: proposed note names, readable statements, and
  exact Lean signatures.
- `lean/PDEBase/HamiltonJacobi/LagrangianOfHamiltonian.lean` (namespace `PDEBase.HamiltonJacobi`):
  - `lagrangianOfHamiltonian` (Definition 2.13): parameter-dependent Legendre transform in the
    momentum variable via `AnalysisBase.Convex.conjugate`.
  - `lagrangianOfHamiltonian_eq_iSup`, `convexOn_lagrangianOfHamiltonian`,
    `superlinear_lagrangianOfHamiltonian`, `lagrangianOfHamiltonian_biconjugate` (Theorem 2.16).
  - `lagrangianOfHamiltonian_bounded_on_ball`, `lagrangianOfHamiltonian_uniformContinuousOn_ball`
    (Lemma 2.20, `L ∈ BUC(ℝⁿ × B(0, R))` for each `R > 0`).
  - `lagrangianOfHamiltonian_uniform_superlinear`, `lagrangianOfHamiltonian_tendsto_iInf_div_norm`
    (Lemma 2.20, uniform superlinearity of `L`).
  - `lagrangianOfHamiltonian_subdifferential_zero_bounded`,
    `lagrangianOfHamiltonian_subgradient_zero_bounded` (Lemma 2.20, uniform bound on subgradients
    of `L(x, ·)` at `0`, in both `AnalysisBase.Convex.subdifferential` and Euclidean vector forms).

## Existing Library / Mathlib Reuse

- Reused `exists_conjugate_maximizer`, `convexOn_conjugate_of_superlinear`,
  `superlinear_conjugate`, and `biconjugate_eq_of_superlinear` from
  `PDEBase.HamiltonJacobi.HopfLaxSolution` (`lean/PDEBase/HamiltonJacobi/HopfLaxSolution.lean`),
  `Superlinear` from `PDEBase.HamiltonJacobi.HopfLax`, and `AnalysisBase.Convex.conjugate` and
  `AnalysisBase.Convex.subdifferential` from `lean/AnalysisBase/Spec/Convex/Basic.lean`.

## New Definitions (Requiring Owner Approval)

1. `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian`
   (`lean/PDEBase/HamiltonJacobi/LagrangianOfHamiltonian.lean`)

## Proof Fidelity, Misprints, and Remaining Items

- Theorem 2.16 applies the existing single-variable Fenchel duality results in
  `HopfLaxSolution.lean` pointwise in `x`.
- Lemma 2.20 proves `L ∈ BUC(ℝⁿ × B(0, R))` via a uniform maximizer cutoff radius `R'` derived
  from uniform superlinearity of `H`, proves uniform superlinearity of `L` from uniform boundedness
  of `H` on balls, and proves the subgradient bound at `0` by Tran's exact argument
  (`chapter2-HJ.tex`, lines 729–739).
- No misprints were found in Definition 2.13, Theorem 2.16, or Lemma 2.20.
- Nothing is left unproved.

## Verification

- `lake build PDEBase.HamiltonJacobi.LagrangianOfHamiltonian check_axioms`: succeeded.
- `lake exe check_axioms PDEBase.HamiltonJacobi.LagrangianOfHamiltonian`:
  `check_axioms: OK (152 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK`, `check_axioms: OK`,
  `coherence: 686 notes, 0 problems`).
