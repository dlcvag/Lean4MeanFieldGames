# Fidelity audit: `Dirichlet-Viscosity-Example`

- **Note:** `vault/PDEBase/HamiltonJacobi/Dirichlet-Viscosity-Example.md`
- **Lean declarations:**
  - `PDEBase.HamiltonJacobi.example_E4_no_classical_solution`
  - `PDEBase.HamiltonJacobi.example_E4_id_isDirichletViscositySolution`
- **Challenge:** `Challenges/PDEBase/HamiltonJacobi/BoundaryViscosity.lean` (lines 61–76) and `Challenges/PDEBase/HamiltonJacobi/BoundaryViscosity.json`
- **Implementation:** `lean/PDEBase/HamiltonJacobi/BoundaryViscosity.lean` (lines 387–436)
- **Fingerprint:** `345b46a4962c317174eeeec23772d04fcb8f3e899bd9067a51890f28e2efe779`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix E, Example E.4 (`appendix-boundary-value.tex`, lines 174–201), using the Dirichlet problem setup of lines 154–171 and Definition E.1 (lines 35–58).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `appendix-boundary-value.tex` (lines 154–201):
- **Dirichlet boundary value problem (lines 154–171):** $F(x, u, Du) = 0$ in $U$, $u = g$ on $\partial U$ ($g \in C(\partial U)$), special case of `\eqref{HJ-boundary}` with $B(x, z, p) = z - g(x)$.
- **Example E.4 (lines 174–201):** Take $n = 1$, $U = (0, 1)$, $F(x, z, p) = p - 1$ for $(x, z, p) \in [0, 1] \times \mathbb{R} \times \mathbb{R}$, and $g \equiv 0$ on $[0, 1]$, giving `\eqref{ex-Dirichlet}`: $u'(x) - 1 = 0$ in $(0, 1)$ with $u(0) = u(1) = 0$.
  1. `\eqref{ex-Dirichlet}` does not admit any classical solution with $u(0) = u(1) = 0$.
  2. $u(x) = x$ for $x \in [0, 1]$ is a viscosity solution of `\eqref{ex-Dirichlet}` (with boundary condition in the viscosity sense of Definition E.1).

## Binder and hypothesis audit

Neither theorem takes outer parameters or hypotheses, matching Tran's concrete 1D Example E.4. The bound variables inside the two statements are:

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `u` (in `example_E4_no_classical_solution`) | `u : ℝ → ℝ` (existentially negated) | source | Candidate classical solution $u$, required only to be continuous on $[0, 1]$ and differentiable on $(0, 1)$ with $u'(x) - 1 = 0$ and $u(0) = u(1) = 0$ (weakest reading of classical solution, hence strongest nonexistence claim). |
| `x` (in `example_E4_no_classical_solution`) | `x ∈ Set.Ioo (0 : ℝ) 1` | source | Interior point of $U = (0, 1)$ where $u$ is differentiable and solves $u'(x) - 1 = 0$. |
| `p` (in `example_E4_id_isDirichletViscositySolution`) | `p : ℝ` (in `fun _ _ p => p - 1`) | source | Derivative argument of $F(x, z, p) = p - 1$. |
| `x` (in `example_E4_id_isDirichletViscositySolution`) | `x : ℝ` (in `fun x => x`) | source | Spatial variable in $u(x) = x$ on $U = (0, 1)$. |

No `excess` hypotheses appear.

## Constants, witnesses, and definitions in the statements

- Neither conclusion introduces existential constants or witnesses.
- `example_E4_no_classical_solution`: explicitly requires `DifferentiableAt ℝ u x` for every `x ∈ Set.Ioo 0 1`, ensuring `deriv u x` is the genuine derivative (never Mathlib's junk `0`). Ruling out `ContinuousOn u (Icc 0 1)` with `DifferentiableAt` and `deriv u x - 1 = 0` on `Ioo 0 1` immediately rules out any $C^1([0, 1])$ or $C([0, 1]) \cap C^1((0, 1))$ classical solution.
- `PDEBase.HamiltonJacobi.IsDirichletViscositySolution1D` (`lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:135–136`): unfolds to `IsBoundaryViscositySolution1D U F (fun x z _ => z - g x) u`. Here $u(x) = x$ is globally smooth (hence $u \in C([0, 1])$ as required by Tran's Definition E.1), and testing against globally $C^1(\mathbb{R})$ functions `ContDiff ℝ 1 φ` is equivalent on $[0, 1]$ to Tran's $\varphi \in C^1([0, 1])$ (since any $\varphi \in C^1([0, 1])$ extends affinely outside $[0, 1]$ to a $C^1(\mathbb{R})$ function with the same values on $[0, 1]$ and same derivatives at every point of $[0, 1]$). By `isBoundaryViscositySolution_one_iff`, this agrees with the $n = 1$ Euclidean definition `IsBoundaryViscositySolution`.

## Vacuity, prose, and coherence checks

- **Non-vacuity and non-triviality:** Both theorems are unconditional statements about concrete equations and functions. Part 1 cannot hold vacuously via `deriv` junk values because `DifferentiableAt` is part of the negated existential; part 2 quantifies over globally `ContDiff ℝ 1` test functions so `deriv φ x₀` is always genuine. Both statements are non-trivial (e.g., $u(x) = 0$ is not a Dirichlet viscosity solution of $u' - 1 = 0$ on $(0, 1)$).
- **Challenge/implementation match:** `Challenges/PDEBase/HamiltonJacobi/BoundaryViscosity.lean:64–76` matches `lean/PDEBase/HamiltonJacobi/BoundaryViscosity.lean:387–404` and `Challenges/PDEBase/HamiltonJacobi/BoundaryViscosity.json`.
- **Vault note accuracy:** The note's statement, why-it-matters, proof idea, fidelity section (`appendix-boundary-value.tex`, lines 174–201), and vacuity check accurately match the Lean declarations and Tran (2021).
- **Coherence:** `mfg.py coherence` on `docs/tran-ch7-notes` reports `1245 notes, 9 problems`, none involving `Dirichlet-Viscosity-Example`.
