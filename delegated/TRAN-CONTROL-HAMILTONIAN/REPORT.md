# Report: `TRAN-CONTROL-HAMILTONIAN`

## Summary

Formalized the optimal control Hamiltonian (`chapter2-HJ.tex`, lines 150–153) and Theorem 2.4
(`chapter2-HJ.tex`, lines 165–177; proof at lines 179–195) from Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, in
`lean/PDEBase/Control/ControlHamiltonian.lean`, together with its proposal in
`docs/proposals/TRAN-CONTROL-HAMILTONIAN.md`.

## Files Created

- `docs/proposals/TRAN-CONTROL-HAMILTONIAN.md`: proposed note names, readable statements, and
  exact Lean signatures.
- `lean/PDEBase/Control/ControlHamiltonian.lean` (namespace `PDEBase.Control`):
  - `controlHamiltonian`: `H(x, p) = ⨆ v : V, (-inner ℝ (b x v) p - f x v)`.
  - `bddAbove_controlHamiltonian_family`: upper bound for the family defining `controlHamiltonian`.
  - `exists_controlHamiltonian_eq`: attainment of the supremum when `V` is a nonempty compact
    space and `v ↦ b x v`, `v ↦ f x v` are continuous.
  - `convexOn_controlHamiltonian`: Theorem 2.4(a), convexity of `p ↦ H(x, p)`.
  - `abs_controlHamiltonian_sub_le`: Theorem 2.4(b), joint Lipschitz estimate
    `|H(x, p) - H(z, q)| ≤ (L_b * ‖p‖ + L_f) * ‖x - z‖ + C_b * ‖p - q‖`.
  - `abs_controlHamiltonian_sub_momentum_le`, `abs_controlHamiltonian_sub_space_le`: the two
    separate structure-condition estimates of Theorem 2.4(b) with explicit constants.
  - `continuous_controlHamiltonian`: Theorem 2.4(a), continuity of `(x, p) ↦ H(x, p)`.

## Existing Library / Mathlib Reuse

- Searched `lean/` and Mathlib for `controlHamiltonian`; none existed.
- Reused Mathlib's `IsCompact.exists_isMaxOn`, `abs_real_inner_le_norm`, `ConvexOn`, and `ciSup`.

## New Definitions (Requiring Owner Approval)

1. `PDEBase.Control.controlHamiltonian` (`lean/PDEBase/Control/ControlHamiltonian.lean`)

## Proof Fidelity, Misprints, and Remaining Items

- Every theorem follows Tran's proof verbatim (`chapter2-HJ.tex`, lines 179–195), keeping the
  book's exact signs and generalizing to explicit separate bounds/Lipschitz constants `C_b`, `L_b`,
  `C_f`, `L_f` (which specialize to `C` and `C * (1 + ‖p‖)` when all four equal `C`).
- No misprints were found in lines 150–195 of `chapter2-HJ.tex`.
- Nothing is left unproved.

## Verification

- `lake build PDEBase.Control.ControlHamiltonian check_axioms`: succeeded with zero warnings
  (besides the standard `import Mathlib` module-system notice).
- `lake exe check_axioms PDEBase.Control.ControlHamiltonian`:
  `check_axioms: OK (10 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK`, `check_axioms: OK`,
  `coherence: 686 notes, 0 problems`).
