# Independent comparison for `Frechet-Subgradient`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Definition 1.7 (`chapter1-HJ.tex`, lines 392–399), for an open $\Omega \subset \mathbb{R}^n$, a function $u : \Omega \to \mathbb{R}$, and $x \in \Omega$, a vector $p \in \mathbb{R}^n$ is a Fréchet subgradient of $u$ at $x$ ($p \in D^- u(x)$) iff
$$\liminf_{y \to x, \, y \neq x} \frac{u(y) - u(x) - p \cdot (y - x)}{|y - x|} \ge 0,$$
equivalently for every $\varepsilon > 0$ there is a neighborhood of $0$ on which $u(x) + p \cdot h - \varepsilon |h| \le u(x + h)$.

## Five definition checks

1. **Body:** `def IsSubgradient (u : E → ℝ) (x p : E) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (0 : E), u x + inner ℝ p h - ε * ‖h‖ ≤ u (x + h)`. Exact $\varepsilon$-neighborhood characterization of Tran's $\liminf \ge 0$ condition, with no division by `‖h‖` or `EReal` liminf junk values.
2. **Carrier and type:** A `Prop` predicate on a real inner product space `E`, `u : E → ℝ`, and `x p : E`. Generalizing from $\mathbb{R}^n$ to a real inner product space `E` is permitted by `plan.md` section 14 (the $\varepsilon$-form and its equivalence with $\liminf \ge 0$ hold in any real inner product space: for $h \neq 0$ near $0$, $(u(x+h) - u(x) - \langle p, h \rangle)/\|h\| \ge -\varepsilon$ iff $u(x) + \langle p, h \rangle - \varepsilon \|h\| \le u(x+h)$).
3. **Well-definedness independent of representatives:** `u`, `x`, `p` are concrete objects with no quotient or representative ambiguity. Because `∀ᶠ h in 𝓝 0` is purely local at `x`, defining `u` on all of `E` rather than on an open $\Omega \ni x$ yields the exact same condition.
4. **Characterization vs. mere consistency:** Exact characterization of membership $p \in D^- u(x)$ in Tran's Definition 1.7.
5. **Arbitrary choice and junk values:** None. No `Classical.choose`, division, derivative, or `EReal` operation appears.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | ruled | Generalization from $\mathbb{R}^n$ to a real inner product space allowed by plan.md section 14 (the $\varepsilon$-characterization and its $\liminf \ge 0$ equivalence hold verbatim in any real inner product space). |
| `[NormedAddCommGroup E]` | typing | Normed group structure required for `‖h‖`, `𝓝 0`, and `InnerProductSpace ℝ E`. |
| `[InnerProductSpace ℝ E]` | ruled | Real inner product structure supplying `inner ℝ p h`, generalizing $\mathbb{R}^n$ per plan.md section 14. |
| `(u : E → ℝ)` | source | Real-valued function $u$ (only its germ at `x` enters). |
| `(x : E)` | source | Base point $x$ where the subgradient is tested. |
| `(p : E)` | source | Candidate Fréchet subgradient vector $p$. |

## Note vs. Lean check

The note accurately describes `AnalysisBase.Convex.IsSubgradient`, its equivalence with Tran's Definition 1.7, and its distinction from the global convex subdifferential. No discrepancies found.
