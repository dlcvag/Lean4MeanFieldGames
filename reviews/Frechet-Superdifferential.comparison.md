# Independent comparison for `Frechet-Superdifferential`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Definition 1.7 (`chapter1-HJ.tex`, lines 392–399), for an open $\Omega \subset \mathbb{R}^n$, $u : \Omega \to \mathbb{R}$, and $x \in \Omega$, the Fréchet superdifferential is
$$D^+ u(x) = \left\{p \in \mathbb{R}^n : \limsup_{y \to x, \, y \neq x} \frac{u(y) - u(x) - p \cdot (y - x)}{|y - x|} \le 0\right\},$$
equivalently the set of $p \in \mathbb{R}^n$ such that for every $\varepsilon > 0$ there is a neighborhood of $0$ on which $u(x + h) \le u(x) + p \cdot h + \varepsilon |h|$.

## Five definition checks

1. **Body:** `def frechetSuperdiff (u : E → ℝ) (x : E) : Set E := {p : E | IsSupergradient u x p}` where `IsSupergradient u x p := ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (0 : E), u (x + h) ≤ u x + inner ℝ p h + ε * ‖h‖`. Exact $\varepsilon$-characterization of Tran's $\limsup \le 0$ condition.
2. **Carrier and type:** Returns `Set E` for a real inner product space `E`, `u : E → ℝ`, and `x : E`. Generalizing from $\mathbb{R}^n$ to a real inner product space `E` is permitted by `plan.md` section 14 (the $\varepsilon$-form and its equivalence with $\limsup \le 0$ hold verbatim in any real inner product space: for $h \neq 0$ near $0$, $(u(x+h) - u(x) - \langle p, h \rangle)/\|h\| \le \varepsilon$ iff $u(x+h) \le u(x) + \langle p, h \rangle + \varepsilon \|h\|$).
3. **Well-definedness independent of representatives:** `u` and `x` are concrete objects with no representative ambiguity. Because `IsSupergradient` uses `∀ᶠ h in 𝓝 0`, `frechetSuperdiff u x` depends only on the germ of `u` at `x`.
4. **Characterization vs. mere consistency:** Exact characterization of Tran's $D^+ u(x)$.
5. **Arbitrary choice and junk values:** None. No `Classical.choose`, division, derivative, or `EReal` limsup is used.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | ruled | Generalization from $\mathbb{R}^n$ to a real inner product space allowed by plan.md section 14 (the $\varepsilon$-form and its $\limsup \le 0$ equivalence hold in any real inner product space). |
| `[NormedAddCommGroup E]` | typing | Normed group structure required for `‖h‖`, `𝓝 0`, and `InnerProductSpace ℝ E`. |
| `[InnerProductSpace ℝ E]` | ruled | Real inner product structure supplying `inner ℝ p h`, generalizing $\mathbb{R}^n$ per plan.md section 14. |
| `(u : E → ℝ)` | source | Real-valued function $u$ (only its germ at `x` enters). |
| `(x : E)` | source | Base point $x$ at which $D^+ u(x)$ is taken. |

## Note vs. Lean check

The note accurately describes `AnalysisBase.Convex.frechetSuperdiff` and its relation to `IsSupergradient` and Tran's Definition 1.7. No discrepancies found.
