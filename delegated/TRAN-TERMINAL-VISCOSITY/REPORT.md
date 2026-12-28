# Report: `TRAN-TERMINAL-VISCOSITY`

## Summary

All four items requested in `TASK.md` from Chapter 3 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter3-HJ.tex`, lines 118–139, 207–214, and 233–245), have been stated in `docs/proposals/TRAN-TERMINAL-VISCOSITY.md` and proved without `sorry` in `lean/PDEBase/HamiltonJacobi/TerminalViscosity.lean` (namespace `PDEBase.HamiltonJacobi`).

## What Was Stated and Proved

1. **Definition 3.1** (`chapter3-HJ.tex`, lines 118–133; Remark 3.2, lines 137–139):
   - `IsTerminalViscositySubsolution`, `IsTerminalViscositySupersolution`, `IsTerminalViscositySolution`: terminal-value viscosity subsolutions, supersolutions, and solutions of `u_t + H(t, x, Du) = 0` on `I × ℝ^d`, with the reversed test-function inequalities relative to initial value problems (`IsViscositySubsolution`, `IsViscositySupersolution`, `IsViscositySolution`).
2. **Time reversal** (not stated explicitly in the book; bridges Definition 3.1 to the library's IVP definitions, as used implicitly in Section 3.3, lines 605–640):
   - `isTerminalViscositySubsolution_iff_timeReverse`
   - `isTerminalViscositySupersolution_iff_timeReverse`
   - `isTerminalViscositySolution_iff_timeReverse`
   Proves that `u` is a terminal-value viscosity subsolution/supersolution/solution of `u_t + H(t, x, Du) = 0` on `(0, T) × ℝ^d` if and only if `(t, x) ↦ u(T - t, x)` is an initial-value viscosity subsolution/supersolution/solution of `v_t - H(T - t, x, Dv) = 0` on `(0, T) × ℝ^d`.
3. **Comparison and uniqueness for the terminal value problem** (`chapter3-HJ.tex`, line 206):
   - `terminalViscosity_comparison`: derived directly from time reversal and `viscosity_comparison` (`PDEBase.HamiltonJacobi.ViscosityUniqueness`), under its two Lipschitz hypotheses on `H₀(p, x)` and bounded uniform continuity on `[0, T] × ℝ^d`.
   - `terminalViscositySolution_unique`: uniqueness of bounded uniformly continuous terminal-value viscosity solutions with terminal datum `u(T, ·) = g`.
4. **Definition 3.5 and Example 3.7** (`chapter3-HJ.tex`, lines 207–213 and 233–245):
   - `IsaacsMinimaxCondition`: equality `lowerIsaacsHamiltonian f h x p = upperIsaacsHamiltonian f h x p` for all `x, p ∈ ℝⁿ`.
   - `example3_7_lowerIsaacsHamiltonian`, `example3_7_upperIsaacsHamiltonian`, `example3_7_minimaxCondition`: for `n = 2`, `A = B = [-1, 1]`, `f(x, a, b) = (a, b)`, and `h = 0`, both `H⁻(x, p)` and `H⁺(x, p)` equal `|p₁| - |p₂|`, so the minimax condition holds.

## Reuse of Existing Library & Mathlib

- `PDEBase.Spec.HamiltonJacobi.Viscosity` (`IsViscositySubsolution`, `IsViscositySupersolution`, `IsViscositySolution`) and `PDEBase.HamiltonJacobi.ViscosityBasics` (unchanged; mirrored in style).
- `PDEBase.HamiltonJacobi.viscosity_comparison` from `PDEBase.HamiltonJacobi.ViscosityUniqueness`.
- `PDEBase.HamiltonJacobi.lowerIsaacsHamiltonian`, `upperIsaacsHamiltonian` from `PDEBase.HamiltonJacobi.IsaacsHamiltonians`.
- Checked `PDEBase.HamiltonJacobi.ViscosityTerminal` to ensure no name clash.

## New Definitions (Require Owner Approval)

All new definitions stay in `lean/PDEBase/HamiltonJacobi/TerminalViscosity.lean` (never under `Spec/`):
1. `PDEBase.HamiltonJacobi.IsTerminalViscositySubsolution`
2. `PDEBase.HamiltonJacobi.IsTerminalViscositySupersolution`
3. `PDEBase.HamiltonJacobi.IsTerminalViscositySolution`
4. `PDEBase.HamiltonJacobi.IsaacsMinimaxCondition`

## Notes on Book Proofs and Misprints

- **Misprint row 8 (`TRAN-DEF-TEST-GRADIENT`):** In Definition 3.1 (a) and (b) (`chapter3-HJ.tex`, lines 123 and 128), the book prints `H(Du(x₀, t₀))`; we use the corrected reading `H(t₀, x₀, D_x φ(t₀, x₀))` (test-function gradient). No new misprints were found in the covered lines.
- **Touching condition `u(x₀, t₀) = φ(x₀, t₀)` and strictness:** Omitted from `IsTerminalViscositySubsolution`/`Supersolution` to match `PDEBase.Spec.HamiltonJacobi.Viscosity`; mathematically equivalent because shifting `φ` by a constant or adding `±((t - t₀)² + ‖x - x₀‖²)` does not change `fderiv ℝ φ (t₀, x₀)`.
- **Item 2 (Time reversal):** Explicitly noted in the docstrings as not stated in the book (Section 3.3, lines 605–640, passes between terminal and initial value problems implicitly).

## Remaining Work / Uncertainties

None — all four items are proved without `sorry`.

## Verification

- `lake build PDEBase.HamiltonJacobi.TerminalViscosity check_axioms`: passed (0 errors, 0 linter warnings).
- `lake exe check_axioms PDEBase.HamiltonJacobi.TerminalViscosity`: `check_axioms: OK (101 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (23496 declarations in 1060 modules)`, `check_axioms: OK (18783 declarations)`, `coherence: 986 notes, 0 problems`).
