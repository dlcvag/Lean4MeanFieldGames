# Report: `TRAN-STATIC-SUPREMUM`

## Summary

Formalized Lemma 1.29 (`inf of subsolution is subsolution`, `chapter1-HJ.tex`, lines 1458–1467; proof at lines 1476–1499) and the remark before it (`chapter1-HJ.tex`, line 1456) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, in `lean/PDEBase/HamiltonJacobi/StaticSupremum.lean`, with proposal `docs/proposals/TRAN-STATIC-SUPREMUM.md`.

## What was stated and proved

All public declarations live in `namespace PDEBase.HamiltonJacobi` inside `lean/PDEBase/HamiltonJacobi/StaticSupremum.lean`:

1. `isStaticViscositySubsolution_max`: General form of the remark (`chapter1-HJ.tex`, line 1456) — the pointwise maximum of two static viscosity subsolutions of `F(x, u, Du) = 0` on any `Ω ⊆ ℝⁿ` is a static viscosity subsolution (proved directly from `frechetSuperdiff`, requiring no openness of `Ω` or continuity of `F`, `u₁`, `u₂`).
2. `isStaticViscositySubsolution_iSup`: General form of Lemma 1.29 (`chapter1-HJ.tex`, lines 1458–1467) — for open `Ω ⊆ ℝⁿ` and continuous `F` on `Ω × ℝ × ℝⁿ`, the pointwise supremum of a nonempty family of continuous static viscosity subsolutions on `Ω`, if pointwise bounded above (`BddAbove`) and continuous on `Ω`, is a static viscosity subsolution on `Ω`.
3. `isStaticViscositySubsolution_sSup`: Set-family corollary of `isStaticViscositySubsolution_iSup` for Perron's method.
4. `isStaticViscositySubsolution_add_max`: Specialization of `isStaticViscositySubsolution_max` to Tran's static equation `u + H(x, Du) = 0` on `ℝⁿ`.
5. `isStaticViscositySubsolution_add_iSup`: Specialization of `isStaticViscositySubsolution_iSup` to Tran's static equation `u + H(x, Du) = 0` on `ℝⁿ` for continuous `H`.

## Reuse of Mathlib and existing library

- Reused `IsStaticViscositySubsolution` from `PDEBase.HamiltonJacobi.StaticViscosity` and `isStaticViscositySubsolution_iff_contDiff` from `PDEBase.HamiltonJacobi.StaticViscosityTest`.
- Note: `PDEBase.HamiltonJacobi.ViscositySupremum` already had the time-dependent counterpart `isViscositySubsolution_iSup` / `isViscositySubsolution_sSup`, not the static Fréchet-superdifferential version.
- No new definitions were introduced.

## Adherence to Tran's proof and misprint found

- `isStaticViscositySubsolution_iSup` follows Tran's proof (`chapter1-HJ.tex`, lines 1476–1499) step by step: pass to globally `C¹` test functions via `isStaticViscositySubsolution_iff_contDiff`, perturb `φ` to `ψ(x) = φ(x) + ‖x - x₀‖²`, choose `i_k` with `u x₀ - 1 / (k + 1) < f (i_k) x₀`, maximize `f (i_k) - ψ` over `closedBall x₀ r ⊆ Ω` at `x_k`, deduce `x_k → x₀` and `f (i_k) x_k → u x₀`, apply the subsolution test for `f (i_k)` at `x_k` for large `k`, and let `k → ∞`.
- **Misprint found in Tran's proof (not in the statement):**
  - Place: `chapter1-HJ.tex`, line 1495 (proof of Lemma 1.29).
  - Printed: `u_n(x_n) + H(x_n, \varphi(x_n)) \leq 0`.
  - Meant: `u_n(x_n) + H(x_n, D\psi(x_n)) \leq 0` (evaluated at the gradient of the perturbed test function `ψ`, not the scalar value `φ(x_n)`).
  - Our Lean proof uses `gradient ψ (seq k)`, which converges to `gradient ψ x₀ = gradient φ x₀`.

## Verification

- `lake build PDEBase.HamiltonJacobi.StaticSupremum check_axioms`: `Build completed successfully (9058 jobs)` with zero style warnings.
- `lake exe check_axioms PDEBase.HamiltonJacobi.StaticSupremum`: `check_axioms: OK (96 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (22908 declarations in 1036 modules)`, `check_axioms: OK (18195 declarations)`, `coherence: 986 notes, 0 problems`).
