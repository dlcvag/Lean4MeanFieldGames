# Audit comparison: `Static-Viscosity-Comparison`

Verdict: PASS
Rechecked on 7 December 2026; the statement is unchanged.
Rechecked on 10 December 2026; the statement is unchanged.

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.18 (`Comparison principle for static equation`, `chapter1-HJ.tex`, lines 811–831):

Consider the static equation
$$
u(x) + H(x, Du(x)) = 0 \qquad \text{in } \mathbb{R}^n.
$$
Assume `\eqref{con:H-Lip}`: there exists $C > 0$ such that for all $x, y, p, q \in \mathbb{R}^n$,
$$
|H(x, p) - H(y, p)| \le C(1 + |p|)|x - y|, \qquad |H(x, p) - H(x, q)| \le C|p - q|.
$$
Assume $u, v \in \mathrm{BUC}(\mathbb{R}^n)$ (bounded and uniformly continuous on $\mathbb{R}^n$) are a viscosity subsolution and a viscosity supersolution of $u + H(x, Du) = 0$ on $\mathbb{R}^n$, respectively. Then $u(x) \le v(x)$ for all $x \in \mathbb{R}^n$.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticComparison` declares `staticViscosity_comparison` with the exact signature in the note. Allowing `0 ≤ C` instead of `0 < C` is a harmless weakening.
- **Constants and witnesses:** No existential witnesses in the conclusion.
- **Vacuity and junk values:** Satisfiable by $H = 0$, $C = 0$, $u = -1$, $v = 1$ (or $H(x, p) = \|p\|$, $C = 1$, $u = v = 0$). No derivatives with junk values, integrals, suprema, infima, or divisions appear.
- **Mechanical warnings:** None reported for `Static-Viscosity-Comparison`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Theorem 1.18. |
| `{C : ℝ}` | source | Lipschitz constant $C$ in `\eqref{con:H-Lip}`. |
| `(hC : 0 ≤ C)` | source | Nonnegativity of $C$ (weakened from $C > 0$ in Tran line 816). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Static Hamiltonian $H(x, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$. |
| `(hHx : ∀ x y p, abs (H x p - H y p) ≤ C * (1 + ‖p‖) * ‖x - y‖)` | source | First inequality of `\eqref{con:H-Lip}` (line 819). |
| `(hHp : ∀ x p q, abs (H x p - H x q) ≤ C * ‖p - q‖)` | source | Second inequality of `\eqref{con:H-Lip}` (line 820). |
| `{u v : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Subsolution $u$ and supersolution $v$ in Tran Theorem 1.18. |
| `(hu_bdd : Bornology.IsBounded (Set.range u))` | source | Boundedness part of $u \in \mathrm{BUC}(\mathbb{R}^n)$ (line 829). |
| `(hu_uc : UniformContinuous u)` | source | Uniform continuity part of $u \in \mathrm{BUC}(\mathbb{R}^n)$ (line 829). |
| `(hv_bdd : Bornology.IsBounded (Set.range v))` | source | Boundedness part of $v \in \mathrm{BUC}(\mathbb{R}^n)$ (line 829). |
| `(hv_uc : UniformContinuous v)` | source | Uniform continuity part of $v \in \mathrm{BUC}(\mathbb{R}^n)$ (line 829). |
| `(hu_sub : IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) u)` | source | $u$ is a viscosity subsolution of $u + H(x, Du) = 0$ on $\mathbb{R}^n$ (line 829). |
| `(hv_sup : IsStaticViscositySupersolution Set.univ (fun x r p => r + H x p) v)` | source | $v$ is a viscosity supersolution of $v + H(x, Dv) = 0$ on $\mathbb{R}^n$ (line 829). |
