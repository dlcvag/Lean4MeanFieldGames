# Report: `TRAN-ISAACS-HAMILTONIANS`

## Summary

Formalized Lemma 3.3 (`chapter3-HJ.tex`, lines 145–181) and Lemma 3.10 (`chapter3-HJ.tex`, lines 548–567) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, in `lean/PDEBase/HamiltonJacobi/IsaacsHamiltonians.lean`, with the proposal in `docs/proposals/TRAN-ISAACS-HAMILTONIANS.md`:

- `lowerIsaacsHamiltonian`, `upperIsaacsHamiltonian`: lower and upper Isaacs Hamiltonians of a differential game (`chapter3-HJ.tex`, lines 148–149).
- `lowerIsaacsHamiltonian_attained`, `upperIsaacsHamiltonian_attained`: attainment of every inner and outer extremum on compact nonempty spaces `A` and `B`.
- `isaacsHamiltonians_lipschitz_and_le`: **Lemma 3.3** (`chapter3-HJ.tex`, lines 153–166) — Lipschitz bounds `|H^±(x, p) - H^±(x, q)| ≤ C ‖p - q‖` and `|H^±(x, p) - H^±(y, p)| ≤ C (1 + ‖p‖) ‖x - y‖` with the exact constant `C` from `f, h`, and the inequality `H⁻(x, p) ≤ H⁺(x, p)`.
- `isaacsHamiltonians_dual_lipschitz`: corollary of Lemma 3.3 in the dual-functional form `H₀ p x` expected by `PDEBase.HamiltonJacobi.viscosity_comparison`.
- `lipschitz_hamiltonian_eq_max_min`: **Lemma 3.10** (`chapter3-HJ.tex`, lines 548–567) — representation of a `C`-Lipschitz Hamiltonian on `closedBall 0 R` as `sup_{a ∈ closedBall 0 R} inf_{b ∈ closedBall 0 1} (H(x, a) + C ⟪p - a, b⟫_ℝ)` with both extrema attained.

Nothing was left unproved.

## Findings & Clarifications

1. **Nonemptiness of `A` and `B`:** In Lemma 3.3 (`chapter3-HJ.tex`, lines 49–55, 145–166), the book assumes `A` and `B` are compact metric spaces without explicitly assuming nonemptiness; we assume `[Nonempty A] [Nonempty B]` (and only `[CompactSpace A] [CompactSpace B]`, which holds for every compact metric space).
2. **Minimal hypothesis for Lemma 3.10:** `chapter3-HJ.tex` line 549 invokes all of (3.20) (`con:H-Lip-terminal formula`, lines 532–538), whereas its proof (lines 558–567) uses only the `p`-Lipschitz bound `|H x p - H x q| ≤ C * ‖p - q‖` (`0 ≤ C`). Our theorem states only that hypothesis (plus `0 ≤ R`).
3. **Adherence to the book's proofs:** Part (i) of Lemma 3.3 (omitted in the book as straightforward) is proved directly from the uniform bounds on `f` and `h`. Part (ii) of Lemma 3.3 and both steps of Lemma 3.10 follow the book's proofs directly.

## New Public Definitions (for owner approval)

In `lean/PDEBase/HamiltonJacobi/IsaacsHamiltonians.lean`, namespace `PDEBase.HamiltonJacobi`:

- `lowerIsaacsHamiltonian`
- `upperIsaacsHamiltonian`

## Verification

- `lake build PDEBase.HamiltonJacobi.IsaacsHamiltonians check_axioms`: succeeded (`Build completed successfully (9053 jobs)`), zero errors and zero style warnings.
- `lake exe check_axioms PDEBase.HamiltonJacobi.IsaacsHamiltonians`: `check_axioms: OK (15 declarations)`.
- `python3 tools/mfg.py check`: exited with code `0` (`check_replay: OK (22650 declarations in 1027 modules), in 233 s`, `check_axioms: OK (17937 declarations)`, `coherence: 986 notes, 0 problems`).
- Only allowed files created/modified:
  - `lean/PDEBase/HamiltonJacobi/IsaacsHamiltonians.lean`
  - `docs/proposals/TRAN-ISAACS-HAMILTONIANS.md`
  - `delegated/TRAN-ISAACS-HAMILTONIANS/REPORT.md`
