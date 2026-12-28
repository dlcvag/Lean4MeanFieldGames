# Independent comparison for `Frechet-Differentials-Limsup-Characterization`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Definition 1.7 (`chapter1-HJ.tex`, lines 392–399), membership $p \in D^+ u(x)$ and $p \in D^- u(x)$ are defined by
$$\limsup_{y \to x, \, y \neq x} \frac{u(y) - u(x) - p \cdot (y - x)}{|y - x|} \le 0, \qquad \liminf_{y \to x, \, y \neq x} \frac{u(y) - u(x) - p \cdot (y - x)}{|y - x|} \ge 0$$
in $[-\infty, +\infty]$. This bridge theorem establishes equivalence between the project's $\varepsilon$-neighborhood definitions (`IsSupergradient`, `IsSubgradient`) and Tran's extended-real limit forms.

## Generalization proof sketch (plan.md section 14)

In any real inner product space $E$, write $q(y) = (u(y) - u(x) - \langle p, y - x \rangle) / \|y - x\| \in \mathbb{R} \subset \mathrm{EReal}$. For any $\varepsilon > 0$ and $y \neq x$ (with $h = y - x$), $u(x + h) \le u(x) + \langle p, h \rangle + \varepsilon \|h\|$ iff $q(y) \le \varepsilon$ (and at $h = 0$ the inequality holds trivially). Thus `IsSupergradient u x p` holds iff for every $\varepsilon > 0$, eventually along `𝓝[≠] x`, $(q(y) : \mathrm{EReal}) \le (\varepsilon : \mathrm{EReal})$, which in the complete linear order `EReal` is equivalent to $\limsup_{\mathcal{N}[\neq] x} (q(y) : \mathrm{EReal}) \le 0$. Even if $E = \{0\}$, `𝓝[≠] x = ⊥`, so `limsup = ⊥ ≤ 0` and `IsSupergradient u x p` also holds trivially. The subgradient / `liminf` equivalence is dual.

## Constants and witnesses

No constants or existential witnesses appear in the conclusions.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | ruled | Generalization from $\mathbb{R}^n$ to a real inner product space allowed by plan.md section 14 (proved above). |
| `[NormedAddCommGroup E]` | typing | Normed group structure required for `‖y - x‖`, `𝓝[≠] x`, and `InnerProductSpace ℝ E`. |
| `[InnerProductSpace ℝ E]` | ruled | Real inner product structure supplying `inner ℝ p (y - x)`, generalizing $\mathbb{R}^n$ per plan.md section 14. |
| `(u : E → ℝ)` | source | Arbitrary real-valued function $u$. |
| `(x : E)` | source | Base point $x$. |
| `(p : E)` | source | Candidate supergradient or subgradient $p$. |

## Note vs. Lean and Challenge check

The note accurately describes both equivalences in `Challenges.AnalysisBase.Convex.FrechetDifferentials`, including the `EReal` codomain, the punctured neighborhood filter `𝓝[≠] x`, and the degenerate $E = \{0\}$ case. No discrepancies or coherence warnings.
