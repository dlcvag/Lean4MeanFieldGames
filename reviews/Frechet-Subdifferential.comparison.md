# Independent comparison for `Frechet-Subdifferential`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Definition 1.7 (and standard variational analysis), for an open set $\Omega \subset \mathbb{R}^n$, a function $u : \Omega \to \mathbb{R}$, and a point $x \in \Omega$, the Fréchet subdifferential of $u$ at $x$ is
$$D^- u(x) = \left\{p \in \mathbb{R}^n : \liminf_{y \to x, \, y \neq x} \frac{u(y) - u(x) - p \cdot (y - x)}{|y - x|} \ge 0\right\},$$
equivalently the set of $p \in \mathbb{R}^n$ such that for every $\varepsilon > 0$ there is a neighborhood of $0$ on which $u(x + h) \ge u(x) + p \cdot h - \varepsilon |h|$.

## Five definition checks

1. **Body:** `def frechetSubdiff (u : E → ℝ) (x : E) : Set E := {p : E | IsSubgradient u x p}`, where `IsSubgradient u x p := ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (0 : E), u x + inner ℝ p h - ε * ‖h‖ ≤ u (x + h)`. This is the exact $\varepsilon$-characterization of the $\liminf \ge 0$ condition (avoiding division by `‖h‖` and `EReal` liminf junk values; equivalence with the `liminf` form is proved in `Frechet-Differentials-Limsup-Characterization`).
2. **Carrier and type:** Returns `Set E` for a real inner product space `E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E]`), `u : E → ℝ`, and `x : E`. Generalizing from $\mathbb{R}^n$ to a real inner product space `E` is permitted by `plan.md` section 14 (no finite-dimensional geometry enters; the definition and its equivalence with the $\liminf$ formulation hold in any real inner product space: if $p$ satisfies the $\varepsilon$-condition then for $h \neq 0$ near $0$, $(u(x+h) - u(x) - \langle p, h \rangle)/\|h\| \ge -\varepsilon$, hence $\liminf \ge 0$, and conversely).
3. **Well-definedness independent of representatives:** `u : E → ℝ` and `x : E` are concrete objects with no quotient or representative ambiguity. Because `IsSubgradient` uses `∀ᶠ h in 𝓝 0`, `frechetSubdiff u x` depends only on the germ of `u` at `x` (so defining `u` on all of `E` rather than an open $\Omega \ni x$ gives the same set).
4. **Characterization vs. mere consistency:** Exact characterization of Tran's $D^- u(x)$.
5. **Arbitrary choice and junk values:** None. No `Classical.choose`, division, derivative, or `EReal` liminf is used.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | ruled | Generalization from $\mathbb{R}^n$ to a real inner product space allowed by plan.md section 14 (the $\varepsilon$-definition and its $\liminf \ge 0$ equivalence hold in any real inner product space). |
| `[NormedAddCommGroup E]` | typing | Normed group structure required for `‖h‖`, `𝓝 0`, and `InnerProductSpace ℝ E`. |
| `[InnerProductSpace ℝ E]` | ruled | Real inner product structure supplying `inner ℝ p h`, generalizing $\mathbb{R}^n$ per plan.md section 14. |
| `(u : E → ℝ)` | source | Real-valued function $u$ (defined on `E`; only values near `x` enter). |
| `(x : E)` | source | Base point $x$ at which $D^- u(x)$ is taken. |

## Note vs. Lean check

The note accurately describes `AnalysisBase.Convex.frechetSubdiff`, its relation to `IsSubgradient` and Tran's Definition 1.7, and its distinction from the global convex subdifferential. No discrepancies found.
