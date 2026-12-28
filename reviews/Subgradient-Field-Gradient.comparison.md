# Fidelity comparison: `Subgradient-Field-Gradient`

Verdict: PASS

## Step 2: Source premises and quantifiers (reconstructed before reading note or Lean)

In Ferreira et al. (2025), *Solving Mean Field Games* (`ferreiraSolvingMeanFieldGames2025`), Section 5 (`eq:inf-conv.diff-relation1`):
- **Setting:** $E = \mathbb{R}^d$ (or a real inner product space $E$).
- **Premises:** $f : E \to \mathbb{R}$, $g : E \to E$ is continuous, and for all $x, y \in E$,
  $$f(x) + \langle g(x), y - x \rangle \le f(y).$$
- **Conclusion:** For every $x \in E$, $f$ is Fréchet differentiable at $x$ with derivative $Df(x) = \langle g(x), \cdot \rangle$.

## Comparison: Source vs. Note vs. Lean

- **Source vs. Note:** The note states: "Let $E$ be a real inner product space, let $f : E \to \mathbb{R}$, and let $g : E \to E$ be continuous with $f(x) + \langle g(x), y - x \rangle \le f(y)$ for all $x, y \in E$. Then $f$ is Fréchet differentiable at every $x$, with $Df(x) = \langle g(x), \cdot \rangle$."
- **Note vs. Lean (`AnalysisBase.Convex.hasFDerivAt_of_continuous_subgradient`):**
  The Lean theorem states:
  ```lean
  theorem hasFDerivAt_of_continuous_subgradient {E : Type*} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} (hg : Continuous g)
      (hsub : ∀ x y, f x + ⟪g x, y - x⟫ ≤ f y) (x : E) :
      HasFDerivAt f (innerSL ℝ (g x)) x
  ```
  - Generalizing from $\mathbb{R}^d$ in `ferreiraSolvingMeanFieldGames2025` to an arbitrary real inner product space `E` is permitted by section 14 of `plan.md`.
  - Independent proof sketch in a general real inner product space $E$: for all $x, y \in E$, the subgradient inequalities at $x$ and $y$ give
    $$0 \le f(y) - f(x) - \langle g(x), y - x \rangle \le \langle g(y) - g(x), y - x \rangle \le \|g(y) - g(x)\| \, \|y - x\|$$
    by Cauchy–Schwarz. Since $g$ is continuous at $x$, $\|g(y) - g(x)\| \to 0$ as $y \to x$, so $f(y) - f(x) - \langle g(x), y - x \rangle = o(\|y - x\|)$ as $y \to x$, which is `HasFDerivAt f (innerSL ℝ (g x)) x`.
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
| `(x : E)` | `source` | Point $x \in E$ where differentiability is asserted |

## Witness Dependency and Definition Closure Check

- **Theorem witness dependency:** The conclusion `HasFDerivAt f (innerSL ℝ (g x)) x` specifies the exact Fréchet derivative `innerSL ℝ (g x)` at `x`, with no existential parameters.
- **Definitions in closure:** Uses only Mathlib's `Continuous`, `inner`, `innerSL`, and `HasFDerivAt`. No project-defined definitions appear in the statement.
- **Vacuity / junk values:** `HasFDerivAt` is an existential assertion that does not use `fderiv`'s junk value (`0`), and all functions are real-valued.

## Mechanical Checks (`mfg.py coherence`)

No mechanical warnings from `mfg.py coherence` apply to this note.
