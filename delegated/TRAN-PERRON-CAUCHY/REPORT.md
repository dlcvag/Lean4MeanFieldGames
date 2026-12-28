# Report: TRAN-PERRON-CAUCHY

## Summary

Formalized the time-dependent supremum lemma and Perron's method for the Hamilton–Jacobi Cauchy
problem from Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*:
- Time-dependent counterpart of Lemma 1.29 (`inf of subsolution is subsolution`,
  `chapter1-HJ.tex`, lines 1458–1467; proof lines 1476–1499) in
  `lean/PDEBase/HamiltonJacobi/ViscositySupremum.lean`.
- Theorem 1.34 (`Perron method for Cauchy problem`, `chapter1-HJ.tex`, lines 1701–1714;
  assumptions lines 1678–1699; proof lines 1727–1772) in
  `lean/PDEBase/HamiltonJacobi/PerronCauchy.lean`.

## New definitions needing owner approval

Two definitions are introduced in `lean/PDEBase/HamiltonJacobi/PerronCauchy.lean` (documented in
`docs/proposals/TRAN-PERRON-CAUCHY.md`):
1. `PDEBase.HamiltonJacobi.perronSubsolutions`
2. `PDEBase.HamiltonJacobi.perronSupremum`

## Results stated and proved

Matching the exact signatures in `docs/proposals/TRAN-PERRON-CAUCHY.md`:

1. `PDEBase.HamiltonJacobi.isViscositySubsolution_iSup` (`ViscositySupremum.lean`):
   indexed-family version of Tran Lemma 1.29 for the time-dependent equation on `I × ℝ^d`.
2. `PDEBase.HamiltonJacobi.isViscositySubsolution_sSup` (`ViscositySupremum.lean`):
   set-family corollary for `sSup {r | ∃ v ∈ F, v z = r}`.
3. `PDEBase.HamiltonJacobi.perronSupremum_isViscositySolution` (`PerronCauchy.lean`):
   Tran Theorem 1.34 — the Perron supremum `perronSupremum H u₀ C₀` is a viscosity solution on
   `(0, ∞) × ℝ^d` and lies between `u₀(x) - C₀ t` and `u₀(x) + C₀ t`.

## Continuity gap in Theorem 1.34 (and Remark 1.35)

- As recorded in the project inventory and noted in `TASK.md`, the printed statement of Theorem
  1.34 omits continuity of the Perron supremum `u`, while its proof (`chapter1-HJ.tex`, line 1728)
  explicitly assumes `u` is continuous. We therefore include
  `ContinuousOn (perronSupremum H u₀ C₀) (Set.Ioi 0 ×ˢ Set.univ)` as an explicit hypothesis in
  `perronSupremum_isViscositySolution` rather than repairing the gap silently.
- Remark 1.35 (`chapter1-HJ.tex`, lines 1774–1784) removes this hypothesis via the upper and lower
  semicontinuous envelopes `u*` and `u_*` and a semicontinuous comparison principle `u* ≤ u_*`.
  Because `PDEBase.HamiltonJacobi.viscosity_comparison` in `ViscosityUniqueness.lean` requires
  both `u` and `v` to be uniformly continuous on `[0, T] × ℝ^d` (not semicontinuous), Remark 1.35
  does not follow directly in a few lines from `viscosity_comparison` and is omitted as instructed.

## Minor imprecision in Tran's proof (line 1757)

In `chapter1-HJ.tex`, line 1757, Tran writes `u(x, t) < φ₂(x, t) - ε` on
`\overline{B}(x₀, r) × [t₀ - r, t₀ + r]`. To ensure `ũ = max(u, ψ + ε) ≤ φ₂` on the ball, one
actually needs `ψ(x, t) + ε ≤ φ₂(x, t)` on the ball (which holds equally by continuity of
`φ₂ - ψ` since `ψ(x₀, t₀) = u(x₀, t₀) < φ₂(x₀, t₀)`). Our proof uses `ψ + ε₁ < φ₂` on
`closedBall (t₀, x₀) r` with `ε ≤ ε₁`.

## Library and Mathlib search

- Verified `StrictExtremaStability.lean` is present in the clone.
- Reused `isViscositySubsolution_of_classical` and `isViscositySupersolution_of_classical` from
  `PDEBase.HamiltonJacobi.ViscosityBasics`.
- No supremum-of-subsolutions lemma or Perron's method theorem existed in `lean/` or Mathlib.

## Files written

- `lean/PDEBase/HamiltonJacobi/ViscositySupremum.lean`
- `lean/PDEBase/HamiltonJacobi/PerronCauchy.lean`
- `docs/proposals/TRAN-PERRON-CAUCHY.md`
- `delegated/TRAN-PERRON-CAUCHY/REPORT.md`

## Verification

- `lake build PDEBase.HamiltonJacobi.ViscositySupremum PDEBase.HamiltonJacobi.PerronCauchy check_axioms`
  (via `mfg.py with-slot`): succeeded with no warnings (aside from the repository-wide
  `import Mathlib` module-system notice) and no `sorry`.
- `lake exe check_axioms PDEBase.HamiltonJacobi.ViscositySupremum`:
  `check_axioms: OK (6 declarations)`.
- `lake exe check_axioms PDEBase.HamiltonJacobi.PerronCauchy`:
  `check_axioms: OK (45 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (17060 declarations in 727 modules)`,
  `check_axioms: OK (13459 declarations)`, `coherence: 986 notes, 0 problems`; pre-existing
  non-fatal `status_edition` LaTeX warning on an unrelated file).
