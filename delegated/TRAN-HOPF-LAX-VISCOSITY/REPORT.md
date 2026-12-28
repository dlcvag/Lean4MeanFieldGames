# Report: `TRAN-HOPF-LAX-VISCOSITY`

## Summary

Formalized the viscosity-solution half of Theorem 2.26 (`chapter2-HJ.tex`, lines 880–894) from
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, in
`lean/PDEBase/HamiltonJacobi/HopfLaxViscosity.lean`, together with its proposal in
`docs/proposals/TRAN-HOPF-LAX-VISCOSITY.md`.

## Files Created

- `docs/proposals/TRAN-HOPF-LAX-VISCOSITY.md`: proposed note names, readable statements, and exact
  Lean signatures.
- `lean/PDEBase/HamiltonJacobi/HopfLaxViscosity.lean` (namespace `PDEBase.HamiltonJacobi`):
  - `hopfLax_isViscositySubsolution`, `hopfLax_isViscositySupersolution`,
    `hopfLax_isViscositySolution_of_lagrangian`: for convex, superlinear `L : ℝⁿ → ℝ`, `H = L*`,
    and `K`-Lipschitz `g`, `(t, x) ↦ hopfLax L g x t` is a viscosity subsolution, supersolution,
    and solution of `∂_t u + H(D_x u) = 0` on `(0, ∞) × ℝⁿ`.
  - `hopfLax_isViscositySolution`: Hamiltonian-first form of Theorem 2.26 (for convex, superlinear
    `H : ℝⁿ → ℝ` and `L = H*`), together with `∀ x, hopfLax L g x 0 = g x`.

## Existing Library / Mathlib Reuse

- Reused `hopfLax`, `hopfLaxInf`, `hopfLaxInf_semigroup`, `lipschitzWith_hopfLaxInf`,
  `hopfLax_of_pos`, `hopfLax_zero`, and `Superlinear.exists_bound` from
  `PDEBase.HamiltonJacobi.HopfLax`.
- Reused `exists_conjugate_maximizer`, `convexOn_conjugate_of_superlinear`,
  `superlinear_conjugate`, `biconjugate_eq_of_superlinear`, and `hopfLaxInf_attained` from
  `PDEBase.HamiltonJacobi.HopfLaxSolution`.
- Reused `IsViscositySubsolution`, `IsViscositySupersolution`, and `IsViscositySolution` from
  `PDEBase.HamiltonJacobi.ViscosityBasics`.

## What the `BUC` Initial-Datum Case Would Need

- As noted in `TASK.md`, the library's `hopfLaxInf_semigroup`, `lipschitzWith_hopfLaxInf`, and
  `hopfLaxInf_attained` assume `LipschitzWith K g`, whereas Tran's Theorem 2.26 assumes
  `g ∈ BUC(ℝⁿ)`. Extending to `g ∈ BUC(ℝⁿ)` would require either:
  1. Proving bounded-initial-data versions of `hopfLaxInf_semigroup` and `hopfLaxInf_attained`
     (using boundedness `|g| ≤ M` in place of Lipschitzness to get coercivity of the infimum and a
     uniform velocity bound on minimizers for `h` bounded away from `0` — note that for `t₀ > 0`,
     `u(t₀ - h, ·)` is bounded and in fact locally Lipschitz for `t₀ - h > 0`), or
  2. Approximating `g ∈ BUC(ℝⁿ)` uniformly by Lipschitz functions `g_k` (e.g. via mollification or
     inf-convolution) and passing to the limit via viscosity stability.
- Uniqueness requires the comparison principle and is outside this packet.

## Proof Fidelity, Definitions, and Misprints

- Follows the dynamic programming proof with `hopfLaxInf_semigroup` in place of the general DPP:
  straight-line comparison for the subsolution inequality, and an attained minimizer from
  `hopfLaxInf_attained` with a uniform coercive velocity bound for the supersolution inequality.
- No new public definitions were introduced.
- No misprints were found in Theorem 2.26 (`chapter2-HJ.tex`, lines 880–925).

## Verification

- `lake build PDEBase.HamiltonJacobi.HopfLaxViscosity check_axioms`: succeeded with zero warnings
  (besides the standard `import Mathlib` module-system notice).
- `lake exe check_axioms PDEBase.HamiltonJacobi.HopfLaxViscosity`:
  `check_axioms: OK (185 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK`, `check_axioms: OK`,
  `coherence: 686 notes, 0 problems`).
