# Fidelity audit: `State-Constraint-Example`

- **Note:** `vault/PDEBase/HamiltonJacobi/State-Constraint-Example.md`
- **Lean declarations:**
  - `PDEBase.HamiltonJacobi.example_E2_zero_solves_interior`
  - `PDEBase.HamiltonJacobi.example_E2_zero_not_stateConstraint`
  - `PDEBase.HamiltonJacobi.example_E2_exp_isStateConstraint`
- **Challenge:** `Challenges/PDEBase/HamiltonJacobi/BoundaryViscosity.lean` (lines 39–60) and `Challenges/PDEBase/HamiltonJacobi/BoundaryViscosity.json`
- **Implementation:** `lean/PDEBase/HamiltonJacobi/BoundaryViscosity.lean` (lines 289–381)
- **Fingerprint:** `00488ca50486094620c071f1a840634f7ad5f16d006ae3315422c117b6260049`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix E, Example E.2 (`appendix-boundary-value.tex`, lines 92–128), using the state-constraint setup of Section E.1 (lines 73–90) and Definition E.1 (lines 35–58).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `appendix-boundary-value.tex` (lines 73–128):
- **State-constraint problem (lines 73–90):** $F(x, u, Du) \le 0$ in $U$ and $F(x, u, Du) \ge 0$ on $\overline{U}$ (equivalently $F = 0$ in $U$ and $F \ge 0$ on $\partial U$) in the viscosity sense of Definition E.1.
- **Example E.2 (lines 92–128):** Take $n = 1$, $U = (-1, 1)$, and $F(x, z, p) = z + |p - 1| - 1$ for $(x, z, p) \in [-1, 1] \times \mathbb{R} \times \mathbb{R}$, giving `\eqref{ex-state-constraint}`: $u(x) + |u'(x) - 1| - 1 \le 0$ in $(-1, 1)$ and $u(x) + |u'(x) - 1| - 1 \ge 0$ on $[-1, 1]$.
  1. $v \equiv 0$ solves $v(x) + |v'(x) - 1| - 1 = 0$ classically in $(-1, 1)$ (lines 104–107).
  2. $v \equiv 0$ is not a viscosity solution of `\eqref{ex-state-constraint}` (tested by $\varphi(x) = x - 1$ at $x_0 = 1$, lines 108–114).
  3. $u(x) = e^{x - 1}$ for $x \in [-1, 1]$ is a viscosity solution of `\eqref{ex-state-constraint}` (lines 115–126; Tran remarks at line 127 without proof that $u$ is unique and defers well-posedness at line 130).

## Binder and hypothesis audit

All three theorems are concrete 1D statements with no outer parameters or hypotheses (besides the interior point `x` in part 1). The bound variables inside the three statements are:

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `x` (in `example_E2_zero_solves_interior`) | `x ∈ Set.Ioo (-1 : ℝ) 1` | source | Interior point $x \in (-1, 1)$ where $v \equiv 0$ solves the PDE classically. |
| `z`, `p` (in `example_E2_zero_not_stateConstraint` and `example_E2_exp_isStateConstraint`) | `fun _ z p => z + abs (p - 1) - 1` (written with absolute-value bars in Lean) | source | Operator $F(x, z, p) = z + \lvert p - 1 \rvert - 1$ on $U = (-1, 1)$. |
| `_` (in `example_E2_zero_not_stateConstraint`) | `fun _ => 0` | source | Candidate function $v \equiv 0$. |
| `x` (in `example_E2_exp_isStateConstraint`) | `fun x => Real.exp (x - 1)` | source | Solution function $u(x) = e^{x - 1}$. |

No `excess` hypotheses appear.

## Constants, witnesses, and definitions in the statements

- None of the three conclusions introduces existential constants or witnesses.
- `example_E2_zero_solves_interior`: `fun _ : ℝ => (0 : ℝ)` is globally smooth, so Mathlib's `deriv` equals its genuine derivative `0` (not a junk value).
- `PDEBase.HamiltonJacobi.IsStateConstraintViscositySolution1D` (`lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:128–132`): requires the subsolution inequality `F x₀ (u x₀) (deriv φ x₀) ≤ 0` for `x₀ ∈ U` when `u - φ` has a strict max on `closure U` (`ContDiff ℝ 1 φ`), and `IsBoundaryViscositySupersolution1D U F F u` (i.e., `0 ≤ F` in `U` and `0 ≤ max F F = F` on `frontier U`).
  - For `U = Set.Ioo (-1 : ℝ) 1`, `closure U = Set.Icc (-1 : ℝ) 1` and `frontier U = {-1, 1}`.
  - Both concrete functions $v \equiv 0$ and $u(x) = e^{x - 1}$ are globally smooth, hence in $C([-1, 1])$ as required by Definition E.1.
  - Testing against globally `ContDiff ℝ 1 φ` on $\mathbb{R}$ is equivalent on $[-1, 1]$ to $\varphi \in C^1([-1, 1])$ by affine extension outside $[-1, 1]$.
  - The 1D formulation on $\mathbb{R}$ corresponds directly to the $n = 1$ Euclidean definition `IsStateConstraintViscositySolution` on `EuclideanSpace ℝ (Fin 1)` (just as `isBoundaryViscositySolution_one_iff` proves for general boundary value problems).

## Vacuity, prose, and coherence checks

- **Non-vacuity and non-triviality:** All three theorems are unconditional statements on concrete smooth functions; `deriv` is applied only to the constant `0` function (part 1) and globally `ContDiff ℝ 1` test functions (parts 2 and 3). Parts 2 and 3 together witness both satisfiability and non-triviality of `IsStateConstraintViscositySolution1D`.
- **Challenge/implementation match:** `Challenges/PDEBase/HamiltonJacobi/BoundaryViscosity.lean:41–59` matches `lean/PDEBase/HamiltonJacobi/BoundaryViscosity.lean:293–329` and `Challenges/PDEBase/HamiltonJacobi/BoundaryViscosity.json:6–8`.
- **Vault note accuracy:** The note's statement, why-it-matters, proof idea (including both endpoints $x_0 = 1$ and $x_0 = -1$), fidelity section (`appendix-boundary-value.tex`, lines 92–128; explicit disclosure that Tran's unproved uniqueness remark is not claimed), and vacuity check accurately match all three Lean declarations and Tran (2021). No entry in `paper_registry/misprints/Tran2021.md` concerns Example E.2.
- **Coherence:** `mfg.py coherence` on `docs/tran-ch7-notes` reports `1245 notes, 9 problems`, none involving `State-Constraint-Example` (the note links to `[[Boundary-Viscosity-Solution-One-Dimensional]]`).
