# Independent comparison for `Frechet-Superdifferential-Negation`

Rechecked on 5 December 2026; the statement is unchanged.

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Proposition 1.10(a) (`chapter1-HJ.tex`, lines 491–495):
For an open set $\Omega \subset \mathbb{R}^n$, any function $u : \Omega \to \mathbb{R}$, and any $x \in \Omega$,
$$D^+ u(x) = -D^- (-u)(x).$$

## Generalization proof sketch (plan.md section 14)

In any real inner product space $E$, $p \in D^+ u(x)$ iff for every $\varepsilon > 0$ and all small $h$, $u(x + h) \le u(x) + \langle p, h \rangle + \varepsilon \|h\|$, iff $-u(x) + \langle -p, h \rangle - \varepsilon \|h\| \le -u(x + h)$, iff $-p \in D^- (-u)(x)$, iff $p \in -D^- (-u)(x)$. Set extensionality gives $D^+ u(x) = -D^- (-u)(x)$.

## Constants and witnesses

No constants or existential witnesses appear in the conclusion.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | ruled | Generalization from $\mathbb{R}^n$ to a real inner product space allowed by plan.md section 14 (proved above). |
| `[NormedAddCommGroup E]` | typing | Normed group structure required for `frechetSuperdiff`, `frechetSubdiff`, and `InnerProductSpace ℝ E`. |
| `[InnerProductSpace ℝ E]` | ruled | Real inner product structure generalizing $\mathbb{R}^n$ per plan.md section 14. |
| `(u : E → ℝ)` | source | Arbitrary real-valued function $u$. |
| `(x : E)` | source | Base point $x$. |

## Note vs. Lean and Challenge check

The Lean theorem and `Challenges.AnalysisBase.Convex.FrechetDifferentials` match verbatim with no excess hypotheses. The note's Statement and Fidelity now accurately state "real inner product space" without claiming completeness, matching the Lean signature exactly. No coherence warnings for this note.
