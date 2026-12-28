# Fidelity audit: `Neumann-Viscosity-Example`

- **Note:** `vault/PDEBase/HamiltonJacobi/Neumann-Viscosity-Example.md`
- **Lean declarations:**
  - `PDEBase.HamiltonJacobi.example_E6_deriv_one_ne_zero`
  - `PDEBase.HamiltonJacobi.example_E6_isNeumannViscositySolution`
- **Challenge:** `Challenges/PDEBase/HamiltonJacobi/BoundaryViscosity.lean` (lines 78–92) and `Challenges/PDEBase/HamiltonJacobi/BoundaryViscosity.json`
- **Implementation:** `lean/PDEBase/HamiltonJacobi/BoundaryViscosity.lean` (lines 438–514)
- **Fingerprint:** `c6ddfe7ed5a1c4b1c02e748b49c27db53404aa2d707d83711cc327dcb4027c68`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix E, Example E.6 (`appendix-boundary-value.tex`, lines 259–290), using the Neumann problem setup of Section E.3 (lines 237–257) and Definition E.1 (lines 35–58).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `appendix-boundary-value.tex` (lines 237–290):
- **Neumann boundary value problem (lines 237–256):** $F(x, u, Du) = 0$ in $U$, $Du(x) \cdot \gamma(x) = g(x)$ on $\partial U$, where $g \in C(\partial U)$ and $\gamma \in C(\partial U, \mathbb{R}^n)$ satisfies $n(x) \cdot \gamma(x) > 0$ on $\partial U$ ($n(x)$ is the outer unit normal to $U$ at $x$). This is the special case of `\eqref{HJ-boundary}` with $B(x, z, p) = p \cdot \gamma(x) - g(x)$.
- **Example E.6 (lines 259–290):** Take $n = 1$, $U = (0, 1)$, $F(x, z, p) = z + p - x - 1$ for $(x, z, p) \in [0, 1] \times \mathbb{R} \times \mathbb{R}$, and $g \equiv 0$ on $[0, 1]$, giving the Neumann problem `\eqref{ex-Neumann}`: $u(x) + u'(x) - x - 1 = 0$ in $(0, 1)$ with $u'(0) = u'(1) = 0$ (outer normal $\gamma(0) = -1$, $\gamma(1) = 1$, so $B(0, z, p) = -p$ and $B(1, z, p) = p$).
  1. The function $u(x) = x + e^{-x}$ for $x \in [0, 1]$ is a viscosity solution of `\eqref{ex-Neumann}` (in the sense of Definition E.1).
  2. The Neumann boundary condition fails classically at $x_0 = 1$: $u'(1) = 1 - e^{-1} > 0$, in particular $u'(1) \ne 0$.

## Binder and hypothesis audit

Neither theorem takes outer parameters or hypotheses, matching Tran's concrete 1D Example E.6. The bound variables inside the two statements are:

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `x` (in `example_E6_deriv_one_ne_zero`) | `x : ℝ` (in `fun x : ℝ => x + Real.exp (-x)`) | source | Spatial variable in $u(x) = x + e^{-x}$, differentiated at $1$. |
| `x`, `z`, `p` (in `example_E6_isNeumannViscositySolution`) | `x z p : ℝ` (in `fun x z p => z + p - x - 1`) | source | Arguments of $F(x, z, p) = z + p - x - 1$. |
| `x` in `γ` (in `example_E6_isNeumannViscositySolution`) | `x : ℝ` (in `fun x => 2 * x - 1`) | source | Continuous vector field $\gamma(x) = 2x - 1$ equal to the outer unit normal on $\partial(0, 1) = \{0, 1\}$: $\gamma(0) = -1 = n(0)$ and $\gamma(1) = 1 = n(1)$. Only boundary values of $\gamma$ enter the predicate. |
| `_` in `g` (in `example_E6_isNeumannViscositySolution`) | `fun _ => 0` | source | Zero Neumann boundary datum $g \equiv 0$. |
| `x` in `u` (in `example_E6_isNeumannViscositySolution`) | `x : ℝ` (in `fun x => x + Real.exp (-x)`) | source | Spatial variable in $u(x) = x + e^{-x}$ on $U = (0, 1)$. |

No `excess` hypotheses appear.

## Constants, witnesses, and definitions in the statements

- Neither conclusion introduces existential constants or witnesses.
- `example_E6_deriv_one_ne_zero`: `fun x : ℝ => x + Real.exp (-x)` is smooth on $\mathbb{R}$, so Mathlib's `deriv ... 1` is its genuine derivative $1 - e^{-1}$ (not a junk value), and stating it is nonzero directly captures the failure of the classical Neumann boundary condition $u'(1) = 0$.
- `PDEBase.HamiltonJacobi.IsNeumannViscositySolution1D` (`lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean:139–140`): unfolds to `IsBoundaryViscositySolution1D U F (fun x _ p => p * γ x - g x) u`.
  - Here `U = Set.Ioo (0 : ℝ) 1`, so `closure U = Set.Icc 0 1` and `frontier U = {0, 1}`.
  - Evaluating `γ x = 2 * x - 1` on `frontier U` gives `γ 0 = -1` and `γ 1 = 1`, matching Tran's outer unit normal condition $n(x) \cdot \gamma(x) > 0$ with the exact outer normals $n(0) = -1$ and $n(1) = 1$ (so $B(0, z, p) = -p$ and $B(1, z, p) = p$). The sign at $x_0 = 0$ is essential: using $+1$ at $0$ would violate the subsolution test for $\varphi(x) = 1 + x$ (where $u - \varphi = e^{-x} - 1$ has a strict maximum at $0$ and $F(0, 1, 1) = 1 > 0$).
  - Although `IsBoundaryViscositySolution1D` omits `ContinuousOn u (closure U)`, the concrete function $u(x) = x + e^{-x}$ is globally smooth, hence in $C([0, 1])$ as required by Definition E.1.
  - Testing against globally $C^1(\mathbb{R})$ functions (`ContDiff ℝ 1 φ`) is equivalent on $[0, 1]$ to Tran's $\varphi \in C^1([0, 1])$ by affine extension outside $[0, 1]$.
  - By `isBoundaryViscositySolution_one_iff`, `IsBoundaryViscositySolution1D` agrees with the $n = 1$ Euclidean definition `IsBoundaryViscositySolution`, where `inner ℝ p (γ x) = p 0 * γ x 0`.

## Vacuity, prose, and coherence checks

- **Non-vacuity and non-triviality:** Both theorems are unconditional statements on concrete smooth functions. `deriv` in part 1 is applied to a globally smooth function; `deriv φ x₀` in part 2 is applied only to globally `ContDiff ℝ 1` test functions. Part 2 is non-trivial: e.g. $v \equiv 0$ is not a Neumann viscosity solution of this problem, since for $\varphi(x) = -(x - 1/2)^2$, $v - \varphi$ has a strict minimum on $[0, 1]$ at $x_0 = 1/2 \in (0, 1)$ with $\varphi'(1/2) = 0$ and $F(1/2, 0, 0) = -3/2 < 0$.
- **Challenge/implementation match:** `Challenges/PDEBase/HamiltonJacobi/BoundaryViscosity.lean:81–92` matches `lean/PDEBase/HamiltonJacobi/BoundaryViscosity.lean:443–460` and `Challenges/PDEBase/HamiltonJacobi/BoundaryViscosity.json:11–12`.
- **Vault note accuracy:** The note's statement, why-it-matters, proof idea (checking interior points, both boundary tests at $0$, and both boundary tests at $1$), fidelity section (`appendix-boundary-value.tex`, lines 259–290, explaining $\gamma(x) = 2x - 1$), and vacuity check accurately match the Lean declarations and Tran (2021). No entry in `paper_registry/misprints/Tran2021.md` concerns Example E.6.
- **Coherence:** `mfg.py coherence` on `docs/tran-ch7-notes` reports `1245 notes, 9 problems`, none involving `Neumann-Viscosity-Example`.
