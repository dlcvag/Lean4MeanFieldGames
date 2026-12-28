# Audit comparison: `Static-Viscosity-Comparison-Modulus`

Verdict: PASS

Rechecked on 9 December 2026; the statement is unchanged.

## Source reconstruction (before reading note and Lean)

- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter1-HJ.tex`, Remark 1.21 (`rem:2-comment`, lines 966–978, condition `\eqref{con:H-modulus}` at lines 970–973) and Corollary 1.20 (lines 957–964).
- **Premises in source:**
  - Spatial dimension $n$, modulus of continuity $\omega : [0, \infty) \to [0, \infty)$ with $\lim_{r \to 0^+} \omega(r) = 0$.
  - Static Hamiltonian $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfying $|H(x, p) - H(y, p)| \le \omega((1 + |p|)|x - y|)$ and $|H(x, p) - H(x, q)| \le \omega(|p - q|)$ for all $x, y, p, q \in \mathbb{R}^n$.
  - Two functions $u, v \in \mathrm{BUC}(\mathbb{R}^n)$ that are a viscosity subsolution and supersolution (resp. both viscosity solutions) of $u + H(x, Du) = 0$ on $\mathbb{R}^n$.
- **Conclusion in source:** $u(x) \le v(x)$ for all $x \in \mathbb{R}^n$ (resp. $u = v$).

## Binder table

Target declarations in `Challenges.PDEBase.HamiltonJacobi.StaticComparisonModulus`:
`staticViscosity_comparison_of_modulus` and `staticViscosity_unique_of_modulus`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` (both) | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Remark 1.21 (extended to include $n = 0$ per `plan.md` section 14). |
| `{ω : ℝ → ℝ}` (both) | source | Modulus of continuity $\omega_H$ in `\eqref{con:H-modulus}` (more general than $[0, \infty) \to [0, \infty)$ since monotonicity/nonnegativity are not assumed). |
| `(hω : Tendsto ω (𝓝[≥] 0) (𝓝 0))` (both) | source | Condition $\lim_{r \to 0^+} \omega_H(r) = 0$ in Tran line 976. |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` (both) | source | Static Hamiltonian $H(x, p)$ on $\mathbb{R}^n \times \mathbb{R}^n$. |
| `(hHx : ∀ x y p, abs (H x p - H y p) ≤ ω ((1 + ‖p‖) * ‖x - y‖))` (both) | source | First inequality of `\eqref{con:H-modulus}` (line 972). |
| `(hHp : ∀ x p q, abs (H x p - H x q) ≤ ω ‖p - q‖)` (both) | source | Second inequality of `\eqref{con:H-modulus}` (line 973). |
| `{u v : EuclideanSpace ℝ (Fin n) → ℝ}` (both) | source | Subsolution/supersolution (or two solutions) $u, v$. |
| `(hu_bdd : Bornology.IsBounded (Set.range u))`, `(hu_uc : UniformContinuous u)` (both) | source | $u \in \mathrm{BUC}(\mathbb{R}^n)$ in Tran Theorem 1.18 / Remark 1.21. |
| `(hv_bdd : Bornology.IsBounded (Set.range v))`, `(hv_uc : UniformContinuous v)` (both) | source | $v \in \mathrm{BUC}(\mathbb{R}^n)$ in Tran Theorem 1.18 / Remark 1.21. |
| `(hu_sub)`, `(hv_sup)` / `(hu_sol)`, `(hv_sol)` | source | Static viscosity subsolution/supersolution (resp. solution) of $u + H(x, Du) = 0$ on $\mathbb{R}^n$. |

## Statement, constants, and fidelity check

- **Note vs. Lean/Challenge:** Both declarations in `Challenges/PDEBase/HamiltonJacobi/StaticComparisonModulus.lean` match the note's Statement and Fidelity sections verbatim.
- **No constants or witnesses:** Direct comparison `∀ x, u x ≤ v x` and uniqueness `u = v`.
- **Vacuity and junk values:** Satisfiable by $H(x, p) = \|p\|$, $\omega(r) = r$, $u = -1$, $v = 1$ (or $u = v = 0$). No unguarded derivatives, integrals, or divisions appear.
- **Coherence warnings:** None reported for `Static-Viscosity-Comparison-Modulus`.

## Verdict

Theorem verdict: **PASS**. Both theorems faithfully formalize Tran (2021), Remark 1.21 (first item) on static viscosity comparison and uniqueness under a modulus condition, with no excess hypotheses.
