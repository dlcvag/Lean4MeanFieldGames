# Audit comparison: `Static-Viscosity-Uniqueness`

Verdict: PASS
Rechecked on 7 December 2026; the statement is unchanged.
Rechecked on 10 December 2026; the statement is unchanged.

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Corollary 1.20 (`chapter1-HJ.tex`, lines 957–964):

Assume `\eqref{con:H-Lip}`: there exists $C > 0$ such that for all $x, y, p, q \in \mathbb{R}^n$,
$$
|H(x, p) - H(y, p)| \le C(1 + |p|)|x - y|, \qquad |H(x, p) - H(x, q)| \le C|p - q|.
$$
If $u, v \in \mathrm{BUC}(\mathbb{R}^n)$ are viscosity solutions of $u + H(x, Du) = 0$ on $\mathbb{R}^n$, then $u = v$.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticComparison` declares `staticViscosity_unique` with the exact signature in the note. Allowing `0 ≤ C` instead of `0 < C` is a harmless weakening.
- **Constants and witnesses:** None in the conclusion (`u = v`).
- **Vacuity and junk values:** Satisfiable by $H = 0$, $C = 0$, $u = v = 0$. No unguarded derivatives, integrals, suprema, infima, or divisions appear.
- **Mechanical warnings:** None reported for `Static-Viscosity-Uniqueness`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Corollary 1.20. |
| `{C : ℝ}` | source | Lipschitz constant $C$ in `\eqref{con:H-Lip}`. |
| `(hC : 0 ≤ C)` | source | Nonnegativity of $C$ (weakened from $C > 0$ in Tran line 816). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Static Hamiltonian $H(x, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$. |
| `(hHx : ∀ x y p, abs (H x p - H y p) ≤ C * (1 + ‖p‖) * ‖x - y‖)` | source | First inequality of `\eqref{con:H-Lip}` (line 819). |
| `(hHp : ∀ x p q, abs (H x p - H x q) ≤ C * ‖p - q‖)` | source | Second inequality of `\eqref{con:H-Lip}` (line 820). |
| `{u v : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Two viscosity solutions $u, v$ in Tran Corollary 1.20. |
| `(hu_bdd : Bornology.IsBounded (Set.range u))` | source | Boundedness part of $u \in \mathrm{BUC}(\mathbb{R}^n)$. |
| `(hu_uc : UniformContinuous u)` | source | Uniform continuity part of $u \in \mathrm{BUC}(\mathbb{R}^n)$. |
| `(hv_bdd : Bornology.IsBounded (Set.range v))` | source | Boundedness part of $v \in \mathrm{BUC}(\mathbb{R}^n)$. |
| `(hv_uc : UniformContinuous v)` | source | Uniform continuity part of $v \in \mathrm{BUC}(\mathbb{R}^n)$. |
| `(hu_sol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u)` | source | $u$ is a viscosity solution of $u + H(x, Du) = 0$ on $\mathbb{R}^n$. |
| `(hv_sol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) v)` | source | $v$ is a viscosity solution of $v + H(x, Dv) = 0$ on $\mathbb{R}^n$. |
