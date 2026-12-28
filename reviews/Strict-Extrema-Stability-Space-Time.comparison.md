# Audit comparison: `Strict-Extrema-Stability-Space-Time`

Verdict: PASS

Rechecked on 10 December 2026; the statement is unchanged.

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Lemma 1.12 (`Stability lemma`, `chapter1-HJ.tex`, lines 624–629), applied on an open space-time cylinder $I \times \mathbb{R}^d$ (as used in Theorems 1.13 and 1.17):

Let $d \in \mathbb{N}$ and let $I \subseteq \mathbb{R}$ be open. Let $\{u_k\}_{k \in \mathbb{N}}$ be continuous on $I \times \mathbb{R}^d$ and converge locally uniformly on $I \times \mathbb{R}^d$ to $v$. Let $\varphi$ be continuous on $\mathbb{R} \times \mathbb{R}^d$, and let $(t_0, x_0) \in I \times \mathbb{R}^d$ be a strict local maximum of $v - \varphi$. Then there exist a strictly increasing map $\sigma : \mathbb{N} \to \mathbb{N}$ and points $z_m \in I \times \mathbb{R}^d$ converging to $(t_0, x_0)$ such that $u_{\sigma(m)} - \varphi$ has a local maximum at $z_m$ for every $m$.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscosityStability` declares `exists_isLocalMax_subseq_tendsto_of_strictLocalMax_spacetime` with the exact signature in the note. Weakening $\varphi \in C^1$ to `Continuous φ`, dropping the normalization $v(t_0, x_0) = \varphi(t_0, x_0)$, and working on any open cylinder $I \times \mathbb{R}^d$ generalize Tran Lemma 1.12 cleanly.
- **Constants and witnesses:** The existential witnesses `σ : ℕ → ℕ` and `z : ℕ → ℝ × EuclideanSpace ℝ (Fin d)` may depend on `I, u, v, φ, t₀, x₀`, matching Tran Lemma 1.12.
- **Vacuity and junk values:** Satisfiable by $I = (0, \infty)$, $u_k = v = -\|x - x_0\|^2 - (t - t_0)^2$, $\varphi = 0$. No derivatives, integrals, suprema, infima, or divisions appear.
- **Mechanical warnings:** None reported for `Strict-Extrema-Stability-Space-Time`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{R}^d$ in the space-time cylinder $I \times \mathbb{R}^d$. |
| `{I : Set ℝ}` | source | Time interval/set $I \subseteq \mathbb{R}$ of the space-time cylinder $I \times \mathbb{R}^d$. |
| `(hI : IsOpen I)` | source | Openness of $I$ (matching $(0, \infty)$ or $(0, T)$ in Tran's Cauchy problems). |
| `{u : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` | source | Approximating sequence $u_k$ (sequential form of $\{u^\varepsilon\}$ in Tran Lemma 1.12). |
| `{v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` | source | Limit function ($u$ in Tran Lemma 1.12). |
| `{φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` | source | Test function $\varphi$ in Tran Lemma 1.12. |
| `{t₀ : ℝ}` | source | Time coordinate of the strict local maximum $(t_0, x_0)$. |
| `(ht₀ : t₀ ∈ I)` | source | Membership $(t_0, x_0) \in I \times \mathbb{R}^d$. |
| `{x₀ : EuclideanSpace ℝ (Fin d)}` | source | Spatial coordinate of the strict local maximum $(t_0, x_0)$. |
| `(hu_cont : ∀ k, ContinuousOn (u k) (I ×ˢ Set.univ))` | source | Continuity of each $u_k$ on $I \times \mathbb{R}^d$ (Tran line 626). |
| `(hφ_cont : Continuous φ)` | source | Continuity of $\varphi$ (weakening $\varphi \in C^1$ in Tran line 625). |
| `(htend : TendstoLocallyUniformlyOn u v atTop (I ×ˢ Set.univ))` | source | Locally uniform convergence $u_k \to v$ on $I \times \mathbb{R}^d$ (Tran line 626). |
| `(hstrict : ∀ᶠ z in 𝓝[≠] (t₀, x₀), v z - φ z < v (t₀, x₀) - φ (t₀, x₀))` | source | Strict local maximum of $v - \varphi$ at $(t_0, x_0)$ (Tran line 625). |
