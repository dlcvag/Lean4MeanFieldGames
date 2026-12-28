# Report: GPV-CHAPTER-5

## Summary

Stated and proved all four requested results from Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (Springer, 2016, `gomespimentelvoskanyan2016`, Chapter 5, §§5.1–5.2, printed pp. 51–53) for smooth spatially periodic solutions on the torus model (`AnalysisBase.Domains`) in `lean/PDEBase/FokkerPlanck/AdjointEstimates.lean`:

1. `PDEBase.FokkerPlanck.adjoint_representation` (Proposition 5.1, printed p. 51): representation formula for solutions of `-u_t + |Du|² / 2 + V = Δu` tested against a smooth solution `ρ` of the adjoint Fokker–Planck equation `ρ_t - div(Du · ρ) = Δρ`.
2. `PDEBase.FokkerPlanck.adjoint_upper_bound` (Proposition 5.2, printed pp. 51–52): upper bound for solutions of `-u_t + |Du|² / 2 + V = Δu` tested against a nonnegative smooth solution `ρ̃` of the controlled adjoint equation `ρ̃_t - div(b · ρ̃) = Δρ̃`.
3. `PDEBase.FokkerPlanck.adjoint_gradient_representation` (Proposition 5.4, printed p. 52): representation formula for the spatial partial derivatives `D_{x_i} u` tested against `ρ`.
4. `PDEBase.FokkerPlanck.adjoint_conserved_quantity` and `PDEBase.FokkerPlanck.adjoint_hamiltonian_conserved` (Proposition 5.5, printed pp. 52–53): conservation of `∫ F(x, Du) ρ dx` along the inviscid adjoint flow when `{H, F} = 0`, and the special case `F = H`.

## Modeling notes

- In the book, (5.2) and (5.3) use singular Dirac initial data `ρ(·, 0) = δ_{x_0}`, so `∫ u(x, 0) ρ(x, 0) dx` evaluates to `u(x_0, 0)` (and `∫ D_{x_i} u(x, 0) ρ(x, 0) dx` to `D_{x_i} u(x_0, 0)`). For smooth periodic solutions on the torus, the left-hand side is stated directly as the pairing over `AnalysisBase.Domains.euclideanCell d`.
- In Proposition 5.5, the book's `∫_{ℝ^d}` on p. 53 is over the torus `𝕋^d` (matching `u ∈ C²(𝕋^d × [0, T])`), and spatial periodicity of `H` and `F` in `x` is stated explicitly.

## Mathlib and library reuse

- Searched `lean/PDEBase/` and Mathlib: none of Propositions 5.1, 5.2, 5.4, or 5.5 existed yet.
- Reused `AnalysisBase.Domains.TorusModel` (`IsPeriodic`, `partialDeriv`, `euclideanCell`, `integrableOn_euclideanCell`) and `AnalysisBase.Domains.BoxIntegrationByParts` (`box_gauss_green`), as well as Mathlib's `ContDiffAt.isSymmSndFDerivAt` (Clairaut symmetry of mixed partials), `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, and Fubini (`integral_prod`, `integral_prod_symm`).

## New definitions

None. No `structure` for classical solutions and no new public definitions were introduced.

## Verification

- `lake build PDEBase.FokkerPlanck.AdjointEstimates check_axioms`: `Build completed successfully (9056 jobs).`
- `lake exe check_axioms PDEBase.FokkerPlanck.AdjointEstimates`: `check_axioms: OK (122 declarations)`
- `python3 tools/mfg.py check`:
  - `check_replay: OK (11228 declarations in 470 modules), in 88 s`
  - `check_axioms: OK (10389 declarations)`
  - `coherence: 462 notes, 0 problems`
  - Note: pre-existing LaTeX failure in `book/PDEBase/Elliptic/Interval-Dirichlet-Comparison.tex` (unrelated to this task); `mfg.py check` exited with code 0.
