# Audit comparison: `Strict-Extrema-Stability`

Verdict: PASS

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Lemma 1.12 (`Stability lemma`, `chapter1-HJ.tex`, lines 624–629):

Let $u \in C(\mathbb{R}^n)$ and $\varphi \in C^1(\mathbb{R}^n)$ (only continuity is needed) be such that $u(x_0) = \varphi(x_0)$ (normalization not needed) for some $x_0 \in \mathbb{R}^n$ and $u - \varphi$ has a strict local maximum (resp. strict local minimum) at $x_0$. Assume $\{u^\varepsilon\}_{\varepsilon > 0} \subset C(\mathbb{R}^n)$ (formalized as a sequence $u_k$, $k \in \mathbb{N}$) converges locally uniformly to $u$ on $\mathbb{R}^n$. Then:
1. For every $r > 0$, for all sufficiently large $k$, $u_k - \varphi$ has a local maximum (resp. minimum) at some point $x \in B(x_0, r)$.
2. There exist points $x_k$ (local maxima/minima of $u_k - \varphi$ for all large $k$) and a strictly increasing subsequence $\sigma(j)$ with $x_{\sigma(j)} \to x_0$.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.StrictExtremaStability` declares all four theorems (`eventually_exists_isLocalMax_in_ball_of_strictLocalMax`, `exists_isLocalMax_subseq_tendsto_of_strictLocalMax`, `eventually_exists_isLocalMin_in_ball_of_strictLocalMin`, `exists_isLocalMin_subseq_tendsto_of_strictLocalMin`) with the exact signatures in the note. Weakening $\varphi \in C^1$ to `Continuous φ`, dropping $v(x_0) = \varphi(x_0)$, and dropping redundant `Continuous v` strictly generalize Tran Lemma 1.12.
- **Constants and witnesses:** In the ball forms, the threshold index $K$ may depend on $r, u, v, \varphi, x_0$; in the subsequence forms, $x$ and $\sigma$ may depend on $u, v, \varphi, x_0$, matching Tran Lemma 1.12.
- **Vacuity and junk values:** Satisfiable by $v(y) = -\|y - x_0\|^2$, $\varphi = 0$, $u_k = v$. No derivatives, integrals, suprema, infima, or divisions appear.
- **Mechanical warnings:** None reported for `Strict-Extrema-Stability`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Lemma 1.12. |
| `{u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Approximating sequence $u_k$ (sequential form of $\{u^\varepsilon\}_{\varepsilon > 0}$ in line 626). |
| `{v : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Limit function ($u$ in Tran line 625). |
| `{φ : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Test function $\varphi$ in Tran line 625. |
| `{x₀ : EuclideanSpace ℝ (Fin n)}` | source | Strict extremum point $x_0 \in \mathbb{R}^n$ in Tran line 625. |
| `(hu_cont : ∀ k, Continuous (u k))` | source | Continuity of each approximant $u_k$ (line 626: $\{u^\varepsilon\} \subset C(\mathbb{R}^n)$). |
| `(hφ_cont : Continuous φ)` | source | Continuity of $\varphi$ (weakening $\varphi \in C^1(\mathbb{R}^n)$ in line 625). |
| `(htend : TendstoLocallyUniformly u v atTop)` | source | Locally uniform convergence $u_k \to v$ on $\mathbb{R}^n$ (line 626). |
| `(hstrict : ∀ᶠ y in 𝓝[≠] x₀, v y - φ y < v x₀ - φ x₀)` (resp. `v x₀ - φ x₀ < v y - φ y`) | source | Strict local maximum (resp. minimum) of $v - \varphi$ at $x_0$ (line 625). |
| `{r : ℝ}` (in ball forms) | source | Ball radius $r$ around $x_0$ ("nearby $x_0$" in line 627). |
| `(hr : 0 < r)` (in ball forms) | source | Positivity of radius $r > 0$ so $B(x_0, r)$ is an open neighborhood of $x_0$. |
