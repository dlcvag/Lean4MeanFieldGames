# Independent comparison for `Frechet-Differentials-Convex`

Rechecked on 5 December 2026; the statement is unchanged.

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Proposition 1.10(b) (`chapter1-HJ.tex`, lines 491–496):
For an open set $\Omega \subset \mathbb{R}^n$, any function $u : \Omega \to \mathbb{R}$, and any $x \in \Omega$, the Fréchet superdifferential $D^+ u(x)$ and Fréchet subdifferential $D^- u(x)$ are convex subsets of $\mathbb{R}^n$ (possibly empty).

## Generalization proof sketch (plan.md section 14)

The result holds in any real inner product space $E$ (without completeness or finite-dimensionality): given $p, q \in D^+ u(x)$ and $a, b \ge 0$ with $a + b = 1$, for any $\varepsilon > 0$ let $U_p, U_q \in \mathcal{N}(0)$ be neighborhoods on which $u(x + h) \le u(x) + \langle p, h \rangle + \varepsilon \|h\|$ and $u(x + h) \le u(x) + \langle q, h \rangle + \varepsilon \|h\|$. On $U_p \cap U_q \in \mathcal{N}(0)$, forming $a$ times the first inequality plus $b$ times the second and using linearity of the inner product and $a + b = 1$ yields $u(x + h) \le u(x) + \langle ap + bq, h \rangle + \varepsilon \|h\|$. Hence $ap + bq \in D^+ u(x)$. The proof for $D^- u(x)$ is identical with reversed inequalities.

## Constants and witnesses

No constants or existential witnesses appear in the conclusion.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | ruled | Generalization from $\mathbb{R}^n$ to a real inner product space allowed by plan.md section 14 (proved above). |
| `[NormedAddCommGroup E]` | typing | Normed group structure required for `frechetSuperdiff`, `frechetSubdiff`, and `InnerProductSpace ℝ E`. |
| `[InnerProductSpace ℝ E]` | ruled | Real inner product structure supplying `inner ℝ p h`, generalizing $\mathbb{R}^n$ per plan.md section 14. |
| `(u : E → ℝ)` | source | Arbitrary real-valued function $u$ (only its germ at `x` enters). |
| `(x : E)` | source | Base point $x$ at which $D^\pm u(x)$ are taken. |

## Note vs. Lean and Challenge check

Both `convex_frechetSuperdiff` and `convex_frechetSubdiff` match `Challenges.AnalysisBase.Convex.FrechetDifferentials` verbatim and have no excess hypotheses. The note's Statement and Fidelity now accurately state "real inner product space" without claiming completeness, matching the Lean signatures exactly. No coherence warnings for this note.
