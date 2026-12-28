# Independent comparison for `Frechet-Differentials-Differentiability`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Proposition 1.10(c) (`chapter1-HJ.tex`, lines 497–498):
For $u : \Omega \to \mathbb{R}$ ($\Omega \subset \mathbb{R}^n$ open) and $x \in \Omega$:
1. $D^+ u(x) \neq \emptyset$ and $D^- u(x) \neq \emptyset$ if and only if $u$ is differentiable at $x$.
2. If $u$ is differentiable at $x$, then $D^+ u(x) = D^- u(x) = \{Du(x)\}$.

## Generalization proof sketch (plan.md section 14)

Both parts hold in any real Hilbert space $E$ (completeness is required so that every continuous linear functional $L \in E^*$ has a Riesz representative $g \in E$ with $L(h) = \langle g, h \rangle$):
- If $p \in D^+ u(x)$ and $q \in D^- u(x)$, then for any $\varepsilon > 0$ and all sufficiently small $h$, $\langle q - p, h \rangle \le \varepsilon \|h\|$. Testing $h = t(q - p)$ for small $t > 0$ gives $\|q - p\| \le \varepsilon$ for all $\varepsilon > 0$, hence $p = q$. Combining the two $\varepsilon$-inequalities yields $|u(x + h) - u(x) - \langle p, h \rangle| \le \varepsilon \|h\|$ for small $h$, so $u$ is Fréchet differentiable at $x$ with derivative $h \mapsto \langle p, h \rangle$.
- Conversely, if $u$ is Fréchet differentiable at $x$, completeness yields $g = \nabla u(x) \in E$ with $u(x + h) = u(x) + \langle g, h \rangle + o(\|h\|)$, hence $g \in D^+ u(x) \cap D^- u(x)$. By the first argument, any $p \in D^+ u(x)$ equals $g \in D^- u(x)$ and any $q \in D^- u(x)$ equals $g \in D^+ u(x)$, so $D^+ u(x) = D^- u(x) = \{\nabla u(x)\}$.

## Constants and witnesses

No constants appear in the conclusions. In the second theorem, `gradient u x` is only evaluated under `hd : DifferentiableAt ℝ u x`, so it is the genuine Fréchet gradient rather than a junk value.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | ruled | Generalization from $\mathbb{R}^n$ to a real Hilbert space allowed by plan.md section 14 (proved above). |
| `[NormedAddCommGroup E]` | typing | Normed group structure required for `frechetSuperdiff`, `frechetSubdiff`, and `DifferentiableAt`. |
| `[InnerProductSpace ℝ E]` | ruled | Real inner product structure generalizing $\mathbb{R}^n$ per plan.md section 14. |
| `[CompleteSpace E]` | ruled | Completeness (Hilbert space) required for Riesz representation / `gradient u x` in the generalization per plan.md section 14. |
| `(u : E → ℝ)` | source | Real-valued function $u$ (no continuity assumed; only its germ at `x` enters). |
| `(x : E)` | source | Base point $x$ where differentiability and $D^\pm u(x)$ are tested. |
| `(hd : DifferentiableAt ℝ u x)` (in the second theorem only) | source | Differentiability hypothesis for the singleton formula $D^+ u(x) = D^- u(x) = \{\nabla u(x)\}$. |

## Note vs. Lean and Challenge check

The note accurately describes both theorems in `Challenges.AnalysisBase.Convex.FrechetDifferentials`, including the Hilbert-space setting, the absence of any continuity hypothesis on `u`, and why `gradient u x` is non-vacuous. No discrepancies or coherence warnings.
