# Report: `GPV-HJ-SUBSOLUTION-ESTIMATES`

## Summary

Completed both results from D. A. Gomes, E. A. Pimentel, and V. Voskanyan, *Regularity Theory for Mean-Field Game Systems* (SpringerBriefs in Mathematics, 2016, `gomesRegularityTheoryMeanField2016`), §3.4:

1. **Integral identity for subsolutions (Lemma 3.17, p. 30)** in `lean/PDEBase/HamiltonJacobi/SubsolutionIntegralIdentity.lean`:
   - `PDEBase.HamiltonJacobi.periodic_cell_ibp_c1`: periodic integration by parts on `euclideanCell d` for `C¹` integer-periodic functions.
   - `PDEBase.HamiltonJacobi.subsolution_integral_identity`: proves both the time-differentiation formula for `s ↦ ∫_{𝕋^d} φ(u(s, x)) dx` and the corrected integral inequality with the factor `1 / γ` from (3.27) restored.
   - `PDEBase.HamiltonJacobi.gpv_lemma_3_17_printed_false`: counterexample proving that the printed display of Lemma 3.17 on p. 30 (which omits `1 / γ`) is false.

2. **Optimal-control upper bound for subsolutions (Proposition 3.12, pp. 27–28)** in `lean/PDEBase/HamiltonJacobi/SubsolutionControlBound.lean`:
   - `PDEBase.HamiltonJacobi.gpv_prop_3_12_printed_false`: counterexample proving that the printed sublinear-only bound `‖u‖_{L^∞} ≤ C + C ‖V‖_{L^p}^{γ' p / (d + γ' p)}` on `𝕋^d × [0, T]` is false for all `d ≥ 1`, `T > 0`, `γ > 1`, `p > d + 1`.
   - `PDEBase.HamiltonJacobi.subsolution_control_bound`: proves the corrected torus bound `u(t, x) ≤ C + C * NV^{γ' p / (d + γ' p)} + C * NV`, retaining the linear `+ C * NV` term coming from the `+ 1` in the `L^{p'}(𝕋^d)` norm of the periodized Gaussian.

3. **Proposal** written to `docs/proposals/GPV-HJ-SUBSOLUTION-ESTIMATES.md` with exact Lean signatures matching both modules character for character.

## Mathematical Findings

- **Lemma 3.17 (p. 30)**: Equation (3.27) has `(1 / γ) |Du|^γ`, but the printed display of Lemma 3.17 omits `1 / γ` in front of `φ'(u) |Du|^γ`. With `d = 1`, `γ = 2`, `φ = id`, `V = 0`, and `u(t, x) = 2 + sin(2πx) + t * (2π² cos²(2πx) + 4π² sin(2πx))`, (3.27) holds with equality at `t = 0` while `-(∫ u_t(0, x)) + ∫ |u_x(0, x)|² = 2π² ∫ cos²(2πx) > 0` (`gpv_lemma_3_17_printed_false`). Restoring `1 / γ` makes the lemma true (`subsolution_integral_identity`).
- **Proposition 3.12 (pp. 27–28)**: For `d ≥ 1`, `γ > 1`, `p > d + 1`, the exponent `θ = γ' p / (d + γ' p)` satisfies `θ < 1`. Taking `V(t, x) = -K`, `u(t, x) = K (T - t)` (`K → +∞`) solves (3.28) with equality, `u ≥ 0`, `u(T, ·) = 0`, `u(0, 0) = K T`, and `‖V‖_{L^p} = K T^{1/p}`, violating any bound of the form `C + C ‖V‖_{L^p}^θ` (`gpv_prop_3_12_printed_false`). In (3.30) on p. 28, the `L^{p'}(𝕋^d)` norm of the periodized Gaussian is bounded by `C(1 + ρ^{-d/p})`, not `C ρ^{-d/p}`; keeping the `+ 1` term gives the corrected bound `C + C * NV^θ + C * NV` (`subsolution_control_bound`).

## Design & Reuse

- No new definitions were introduced.
- Reused `IsPeriodic`, `euclideanCell`, `piCell`, `partialDeriv`, `toLp_cell_measurePreserving`, `integral_lift`, `torusQuotient`, `torusSection`, `cellEquiv`, `integrableOn_euclideanCell` from `AnalysisBase.Domains.TorusModel`, `continuous_boundedOn_cell` from `AnalysisBase.Domains.TorusWeakDerivative`, `integral_mul_fderiv_eq_neg_add_boundary_box` from `AnalysisBase.Domains.BoxIntegrationByParts`, and `heatKernel`, `heatKernel_nonneg`, `integrable_heatKernel`, `integral_heatKernel` from `PDEBase.Parabolic.HeatKernel` / `HeatCauchy`.
- No `sorry`, no custom axioms, no metaprogramming, all lines ≤ 100 columns.

## Verification

- `lake build PDEBase.HamiltonJacobi.SubsolutionIntegralIdentity PDEBase.HamiltonJacobi.SubsolutionControlBound check_axioms`: succeeded with 0 errors and 0 warnings (beyond the standard `import Mathlib` module-system notice).
- `lake exe check_axioms PDEBase.HamiltonJacobi.SubsolutionIntegralIdentity`: `check_axioms: OK (111 declarations)`.
- `lake exe check_axioms PDEBase.HamiltonJacobi.SubsolutionControlBound`: `check_axioms: OK (329 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11302 declarations in 471 modules)`, `check_axioms: OK (10463 declarations)`, `coherence: 462 notes, 0 problems`; pre-existing LaTeX failure in `book/PDEBase/Elliptic/Interval-Dirichlet-Comparison.tex` unrelated to this task).
