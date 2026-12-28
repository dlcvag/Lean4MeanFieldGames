# Report: TRAN-FINITE-SPEED

## Summary

Formalized finite speed of propagation for first-order Hamilton–Jacobi equations from Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*:
- Lemma 1.40 (`lem: finite speed 1`, `chapter1-HJ.tex`, lines 1963–1971; proof lines 1973–2002)
  and Lemma 1.41 (`lem: finite speed 2`, `chapter1-HJ.tex`, lines 2006–2013; proof lines
  2018–2055) in `lean/PDEBase/HamiltonJacobi/FiniteSpeedLemmas.lean`.
- Theorem 1.39 (`thm: finite speed of propagation`, `chapter1-HJ.tex`, lines 1951–1959; proof lines
  2059–2062) in `lean/PDEBase/HamiltonJacobi/FiniteSpeed.lean`.

## Results stated and proved

Matching the exact signatures in `docs/proposals/TRAN-FINITE-SPEED.md`:

1. `PDEBase.HamiltonJacobi.viscositySubsolution_sub_of_sub_sup` (`FiniteSpeedLemmas.lean`):
   Tran Lemma 1.40 — difference `u - v` of a viscosity subsolution and a viscosity supersolution
   is a viscosity subsolution of `∂_t w - C ‖D_x w‖ = 0`.
2. `PDEBase.HamiltonJacobi.viscositySubsolution_nonpos_in_cone` (`FiniteSpeedLemmas.lean`):
   Tran Lemma 1.41 — a bounded, uniformly continuous viscosity subsolution of
   `∂_t w - C ‖D_x w‖ = 0` on `(0, R / C) × ℝ^d` that is nonpositive on `B(0, R)` at `t = 0`
   remains nonpositive on `B(0, R - C t)` for all `t ∈ [0, R / C]`.
3. `PDEBase.HamiltonJacobi.finite_speed_of_propagation` (`FiniteSpeed.lean`):
   Tran Theorem 1.39 — finite speed of propagation for `u ≤ v` on `B(0, R - C t)`.

## Hypotheses omitted in the printed statement

As noted in `TASK.md`, the printed statements of Theorem 1.39, Lemma 1.40, and Lemma 1.41 omit:
- the definition of `C` (the Lipschitz constant from the structure condition `con:H-Lip`,
  `|H₀ p x - H₀ q x| ≤ C ‖p - q‖` and `|H₀ p x - H₀ p y| ≤ C ‖x - y‖ (1 + ‖p‖)`, with `0 ≤ C` in
  Lemma 1.40 and `0 < C` in Lemma 1.41 and Theorem 1.39);
- the regularity class of `u`, `v`, `w` (bounded and uniformly continuous on `[0, R / C] × ℝ^d`,
  matching `PDEBase.HamiltonJacobi.viscosity_comparison`; Lemma 1.40 only needs `ContinuousOn` on
  `I ×ˢ Set.univ`).

Both are stated explicitly in the Lean signatures and docstrings.

## Library and Mathlib search

- Verified `ViscosityTerminal.lean` and `ViscosityUniqueness.lean` are present in the clone.
- Reused `isViscositySupersolution_of_classical` from `PDEBase.HamiltonJacobi.ViscosityBasics`
  and `viscosity_comparison` from `PDEBase.HamiltonJacobi.ViscosityUniqueness`.
- No finite speed of propagation results existed in `lean/` or Mathlib.

## Proof fidelity

- **Lemma 1.40**: follows Tran's variable-doubling proof step by step, localized to a compact
  ball `K = closedBall (t₀, x₀) r ⊆ I ×ˢ Set.univ` with a strict quadratic perturbation `ψ` of
  `φ`, establishing `(1 / ε_k²) (‖x_k - y_k‖² + (t_k - s_k)²) → 0` and combining the sub- and
  supersolution inequalities with the Lipschitz bounds on `H₀`.
- **Lemma 1.41**: follows Tran's barrier construction `ψ^ε(s, y) = ξ_ε(‖y‖ + C s)` using an
  explicit `C¹` nondecreasing cubic Hermite cutoff `ξ_ε` from `0` on `(-∞, R - ε]` to `M` on
  `[R, ∞)`, verifying that `ψ^ε` is a classical (hence viscosity) supersolution on `(0, t) × ℝ^d`
  and applying `viscosity_comparison` on `[0, t] × ℝ^d`.
- **Theorem 1.39**: immediate from Lemmas 1.40 and 1.41 applied to `w = u - v`.

## New definitions

None (all helpers `hermiteCutoff` and `hermiteDeriv` are `private`).

## Source misprints

None beyond the omitted ambient hypotheses (`C` and the bounded uniformly continuous class) noted
above.

## Files written

- `lean/PDEBase/HamiltonJacobi/FiniteSpeedLemmas.lean`
- `lean/PDEBase/HamiltonJacobi/FiniteSpeed.lean`
- `docs/proposals/TRAN-FINITE-SPEED.md`
- `delegated/TRAN-FINITE-SPEED/REPORT.md`

## Verification

- `lake build PDEBase.HamiltonJacobi.FiniteSpeedLemmas PDEBase.HamiltonJacobi.FiniteSpeed check_axioms`
  (via `mfg.py with-slot`): succeeded with no warnings (aside from the repository-wide
  `import Mathlib` module-system notice) and no `sorry`.
- `lake exe check_axioms PDEBase.HamiltonJacobi.FiniteSpeedLemmas`:
  `check_axioms: OK (85 declarations)`.
- `lake exe check_axioms PDEBase.HamiltonJacobi.FiniteSpeed`:
  `check_axioms: OK (87 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (17086 declarations in 727 modules)`,
  `check_axioms: OK (13485 declarations)`, `coherence: 986 notes, 0 problems`; pre-existing
  non-fatal `status_edition` LaTeX warning on an unrelated file).
