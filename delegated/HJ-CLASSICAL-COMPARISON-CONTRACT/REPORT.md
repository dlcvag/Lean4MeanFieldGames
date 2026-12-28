# Report: `HJ-CLASSICAL-COMPARISON-CONTRACT`

## Files written

### Challenge
- `Challenges/PDEBase/HamiltonJacobi/ClassicalComparison.lean` — imports only `Mathlib` and `AnalysisBase.Spec.Domains.Torus`, declares all three proved theorems in `PDEBase.HamiltonJacobi` with signatures copied character-for-character and `sorry` proofs, and uses no file-level `variable` or `universe` lines.
- `Challenges/PDEBase/HamiltonJacobi/ClassicalComparison.json` — lists `PDEBase.HamiltonJacobi.viscous_hj_classical_comparison_timeDependent`, `PDEBase.HamiltonJacobi.viscous_hj_classical_comparison`, and `PDEBase.HamiltonJacobi.viscous_hj_classical_uniqueness` against solution module `PDEBase.HamiltonJacobi.ClassicalComparison`.

### Vault notes
- `vault/PDEBase/HamiltonJacobi/Viscous-HJ-Classical-Comparison.md` → `PDEBase.HamiltonJacobi.viscous_hj_classical_comparison`
- `vault/PDEBase/HamiltonJacobi/Viscous-HJ-Classical-Comparison-Time-Dependent.md` → `PDEBase.HamiltonJacobi.viscous_hj_classical_comparison_timeDependent`
- `vault/PDEBase/HamiltonJacobi/Viscous-HJ-Classical-Uniqueness.md` → `PDEBase.HamiltonJacobi.viscous_hj_classical_uniqueness`

All three notes link `[[Smooth-Periodic-Function]]` in `## Statement` (covering `AnalysisBase.Domains.IsPeriodic` and `AnalysisBase.Domains.partialDeriv`), cite canonical bibliography key `GPV`, omit `task`, and set `authored_by: ["antigravity"]`.

## Unmatched items and blocking definitions

- **Results left out:** None. All three note names in `allowed_paths` match the three public proved theorems in `lean/PDEBase/HamiltonJacobi/ClassicalComparison.lean`.
- **Headline results without a note name:** None. All other declarations in `lean/PDEBase/HamiltonJacobi/ClassicalComparison.lean` are `private` helper lemmas.
- **Definitions blocking a challenge:** None. The only project definitions used in the theorem signatures are `AnalysisBase.Domains.IsPeriodic` and `AnalysisBase.Domains.partialDeriv`, both of which live in `AnalysisBase.Spec.Domains.Torus`.

## Build and validation

- Built `Challenges.PDEBase.HamiltonJacobi.ClassicalComparison` with `lake build Challenges.PDEBase.HamiltonJacobi.ClassicalComparison` (exit code 0; only the expected `sorry` warnings).
- Ran read-only Python validation with `tools/project.py` (`load_notes`, `load_challenges`, `bibliography_keys`) and `tools/book.py` (`check_statement`, `fragment`): all three notes parse cleanly, `GPV` is a valid canonical bibliography key, `check_statement` returned `[]` for all three notes, `fragment` rendered all three cleanly, and a character-for-character regex check confirmed all three challenge signatures match `lean/PDEBase/HamiltonJacobi/ClassicalComparison.lean`.

## Vacuity, fidelity, and uncertainties

- **Vacuity check:** None of the three statements is vacuous or weaker than it reads.
  - Hypotheses are satisfiable (e.g., constant functions $u \equiv c_1, v \equiv c_2$ with $c_2 \le c_1$ for `viscous_hj_classical_comparison_timeDependent` with arbitrary $H$, or whenever $H(\cdot, 0) = 0$ for the autonomous and uniqueness theorems; non-constant periodic solutions of the backward heat equation for $H \equiv 0$).
  - Every evaluation of `deriv` (on `(0, T)`) is guarded by `DifferentiableAt`, every evaluation of `derivWithin` (on `[0, T)` with `0 < T`, hence `UniqueDiffOn`) is guarded by `DifferentiableWithinAt`, and every evaluation of first and second `partialDeriv` is guarded by spatial `ContDiff ℝ 2`, so no derivative can evaluate to a junk `0`. No divisions or integrals appear in the statements.
  - The dimension $d \in \mathbb{N}$ includes $d = 0$, where the spatial domain is a singleton, the Laplacian sum is `0`, and the statements reduce to valid 1D ODE comparison/uniqueness on $[0, T]$.
- **Differences from source (`GPV`, Chapter 3, §3.1, Proposition 3.1, printed p. 19):**
  - Periodic Euclidean torus model (`IsPeriodic`, `partialDeriv`) rather than manifold notation on $\mathbb{T}^d$.
  - Explicit regularity hypotheses on $[0, T]$ and $[0, T)$ or $(0, T)$.
  - $\varepsilon \ge 0$ (covering both viscous $\varepsilon > 0$ and first-order $\varepsilon = 0$) and arbitrary $H$ (no continuity, convexity, or Lipschitz condition).
  - `viscous_hj_classical_comparison_timeDependent` and `viscous_hj_classical_uniqueness` generalize Proposition 3.1 to time-dependent $H(x, t, p)$ and open time interval $(0, T)$ (with a single combined inequality in the comparison theorem), matching GPV's later applications (Remark 5.3, p. 52; Proposition 6.2, p. 62; Propositions 9.6–9.7, p. 86).
  - In `viscous_hj_classical_comparison`, the proof reduces to $(0, T)$ and does not use the differentiability or PDE inequalities at $t = 0$, which are kept in the statement to match GPV's $[0, T)$ domain.
- **Uncertainties:** None.
