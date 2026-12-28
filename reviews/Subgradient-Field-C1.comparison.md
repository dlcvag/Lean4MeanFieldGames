# Fidelity comparison: `Subgradient-Field-C1`

Verdict: PASS

## Step 2: Source premises and quantifiers (reconstructed before reading note or Lean)

In Ferreira et al. (2025), *Solving Mean Field Games* (`ferreiraSolvingMeanFieldGames2025`), and standard convex analysis on inner product spaces:
- **Setting:** $E$ is a real inner product space (or $\mathbb{R}^d$ in the paper).
- **Premises:** $f : E \to \mathbb{R}$, $g : E \to E$ is continuous, and for all $x, y \in E$,
  $$f(x) + \langle g(x), y - x \rangle \le f(y).$$
- **Conclusion:** $f \in C^1(E; \mathbb{R})$ (i.e. $f$ is continuously differentiable on $E$).

## Comparison: Source vs. Note vs. Lean

- **Source vs. Note:** The note states: "Let $E$ be a real inner product space, let $f : E \to \mathbb{R}$, and let $g : E \to E$ be continuous with $f(x) + \langle g(x), y - x \rangle \le f(y)$ for all $x, y \in E$. Then $f$ is continuously differentiable."
- **Note vs. Lean (`AnalysisBase.Convex.contDiff_of_continuous_subgradient`):**
  The Lean theorem states:
  ```lean
  theorem contDiff_of_continuous_subgradient {E : Type*} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} (hg : Continuous g)
      (hsub : ∀ x y, f x + ⟪g x, y - x⟫ ≤ f y) :
      ContDiff ℝ 1 f
  ```
  - Generalizing from $\mathbb{R}^d$ in `ferreiraSolvingMeanFieldGames2025` to an arbitrary real inner product space `E` is permitted by section 14 of `plan.md`.
  - Independent proof sketch in a general real inner product space $E$: for all $x, y \in E$, the subgradient inequalities at $x$ and $y$ give
    $$0 \le f(y) - f(x) - \langle g(x), y - x \rangle \le \langle g(y) - g(x), y - x \rangle \le \|g(y) - g(x)\| \, \|y - x\|$$
    by Cauchy–Schwarz. Since $g$ is continuous at $x$, $\|g(y) - g(x)\| \to 0$ as $y \to x$, so $f$ has Fréchet derivative $\langle g(x), \cdot \rangle$ (`innerSL ℝ (g x)`) at every $x \in E$. Since $x \mapsto \mathrm{innerSL}_{\mathbb{R}}(g(x))$ is the composition of a continuous linear isometry with the continuous map $g$, the derivative is continuous, so `ContDiff ℝ 1 f` holds.
  - Challenge and library signatures match identically.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{E : Type*}` | `typing` | Carrier type of the inner product space |
| `[NormedAddCommGroup E]` | `ruled` | Normed additive group structure on $E$ (generalized from $\mathbb{R}^d$ per section 14 of `plan.md`; see proof sketch above) |
| `[InnerProductSpace ℝ E]` | `ruled` | Real inner product space structure on $E$ (generalized from $\mathbb{R}^d$ per section 14 of `plan.md`; see proof sketch above) |
| `{f : E → ℝ}` | `source` | Real-valued function $f : E \to \mathbb{R}$ |
| `{g : E → E}` | `source` | Subgradient selection $g : E \to E$ |
| `(hg : Continuous g)` | `source` | Continuity of $g$ |
| `(hsub : ∀ x y, f x + inner ℝ (g x) (y - x) ≤ f y)` | `source` | Subgradient inequality at every $x, y \in E$ |

## Witness Dependency and Definition Closure Check

- **Theorem witness dependency:** The conclusion `ContDiff ℝ 1 f` has no existential parameters exposed in the statement.
- **Definitions in closure:** Uses only Mathlib's `Continuous`, `inner`, and `ContDiff`. No project-defined definitions appear in the statement.
- **Vacuity / junk values:** All functions are total and real-valued; `ContDiff ℝ 1 f` is non-vacuous and free of junk values.

## Mechanical Checks (`mfg.py coherence`)

No mechanical warnings from `mfg.py coherence` apply to this note.
