# Audit comparison: `Touching-By-C1-Function-Open`

Verdict: PASS

## Source reconstruction (before reading note and Lean)

- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter1-HJ.tex`, Lemma 1.15 (lines 736–741) and Theorem 1.8 (`thm:subdifferential-equiv`, lines 403–407).
- **Premises in source:**
  - An open subset $\Omega \subseteq \mathbb{R}^n$.
  - A continuous function $u : \Omega \to \mathbb{R}$.
  - A point $x_0 \in \Omega$ at which $u$ is differentiable.
- **Conclusion in source:** There exist $\varphi, \psi \in C^1(\Omega)$ such that $\varphi(x_0) = u(x_0) = \psi(x_0)$, $\varphi(x) < u(x) < \psi(x)$ for $x \in B_r(x_0) \setminus \{x_0\}$ for some $r > 0$ (source prints $v(x)$ for $u(x)$, misprint 2 in `paper_registry/misprints/Tran2021.md`), and $Du(x_0) = D\varphi(x_0) = D\psi(x_0)$.

## Binder table

Target declarations in `Challenges.PDEBase.HamiltonJacobi.TouchingOpen`:
`exists_contDiff_one_touching_above_of_isOpen` and `exists_contDiff_one_touching_strict_of_isOpen`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` (both) | source | Ambient Euclidean dimension $n$ of $\mathbb{R}^n$ (extended to include $n = 0$ per `plan.md` section 14; at $n = 0$ the punctured neighborhood filter is `⊥` so the strict inequality holds vacuously with $\varphi = \psi = u$). |
| `{Ω : Set (EuclideanSpace ℝ (Fin n))}` (both) | source | Open subset $\Omega \subseteq \mathbb{R}^n$ in Tran Lemma 1.15. |
| `(hΩ : IsOpen Ω)` (both) | source | Openness of $\Omega$ in Tran Lemma 1.15. |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}` (both) | source | Function $u$ (total ambient function; only values on $\Omega$ enter). |
| `(hu : ContinuousOn u Ω)` (both) | source | Continuity of $u$ on $\Omega$ in Tran Lemma 1.15. |
| `{x₀ : EuclideanSpace ℝ (Fin n)}` (both) | source | Point $x_0 \in \Omega$ in Tran Lemma 1.15. |
| `(hx₀ : x₀ ∈ Ω)` (both) | source | Membership $x_0 \in \Omega$ in Tran Lemma 1.15. |
| `(hd : DifferentiableAt ℝ u x₀)` (both) | source | Differentiability of $u$ at $x_0$ in Tran Lemma 1.15. |

## Statement, witnesses, and fidelity check

- **Note vs. Lean/Challenge:** Both declarations in `Challenges/PDEBase/HamiltonJacobi/TouchingOpen.lean` match the note's Statement and Fidelity sections verbatim. Producing globally $C^1$ witnesses `φ, ψ : EuclideanSpace ℝ (Fin n) → ℝ` is stronger than $C^1(\Omega)$.
- **Witnesses:** `φ` and `ψ` depend on `(n, Ω, u, x₀)`, matching Tran Lemma 1.15. `∀ᶠ x in 𝓝[≠] x₀, φ x < u x` is equivalent to $\varphi(x) < u(x)$ on $B_r(x_0) \setminus \{x_0\}$ for some $r > 0$.
- **Vacuity and junk values:** Satisfiable by $u(x) = \|x\|^2$, $\Omega = \mathbb{R}^n$, $x_0 = 0$, $\varphi = 0$, $\psi(x) = 2\|x\|^2$. `gradient u x₀`, `gradient φ x₀`, and `gradient ψ x₀` are genuine gradients because `hd : DifferentiableAt ℝ u x₀` and `ContDiff ℝ 1`.
- **Coherence warnings:** None reported for `Touching-By-C1-Function-Open`.

## Verdict

Theorem verdict: **PASS**. Both theorems faithfully formalize Tran (2021), Lemma 1.15 with no excess hypotheses and stronger global $C^1$ witnesses.
