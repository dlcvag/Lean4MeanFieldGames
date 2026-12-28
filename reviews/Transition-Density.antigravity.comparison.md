Verdict: PASS

## Source & Premises Reconstruction

The source is B. Øksendal, *Stochastic Differential Equations* (6th edition, 2003 / 6th corrected printing 2013; `MR2001996`), Section 2.2, printed p. 12, before (2.2.1):
- "Fix $x \in \mathbb{R}^n$ and define
  $$p(t, x, y) = (2\pi t)^{-n/2} \cdot \exp\Bigl(-\frac{\lvert x - y \rvert^2}{2t}\Bigr) \quad \text{for } y \in \mathbb{R}^n, \; t > 0.$$"
- Below (2.2.1), Øksendal adds the measure convention $p(0, x, y)\,dy = \delta_x(y)$, the unit point mass at $x$.

## Comparison: Vault Note vs. Lean Declaration

In `lean/AnalysisBase/Spec/Stochastic/TransitionDensity.lean`, `vault/AnalysisBase/Stochastic/Transition-Density.md` documents:
- `transitionDensity (n : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ := (2 * π * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * t))`

This matches Øksendal's printed formula literally for all $t > 0$ and all $x, y \in \mathbb{R}^n$, with `‖x - y‖` the Euclidean norm.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(n : ℕ)` | source | Ambient dimension $n$ of $\mathbb{R}^n$ in Øksendal Section 2.2. |
| `(t : ℝ)` | source | Time parameter $t$ (intended for $t > 0$ as stated in the note and book). |
| `(x y : EuclideanSpace ℝ (Fin n))` | source | Points $x, y \in \mathbb{R}^n$ with Euclidean norm in Øksendal Section 2.2. |

## Definition Verdicts

1. **Body:** Exact match with $(2\pi t)^{-n/2} \exp(-\lvert x - y \rvert^2 / (2t))$ for $t > 0$, using `Real.rpow` and `Real.exp`.
2. **Carrier or type:** Total function `(n : ℕ) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ`, matching the real-valued transition density.
3. **Well-definedness independently of representatives:** Not a quotient construction; depends directly on `(n, t, x, y)`.
4. **Characterization vs. consistency:** Characterizes Øksendal's $p(t, x, y)$ for all $t > 0$ (integrates to $1$ in $y$ over $\mathbb{R}^n$, including $n = 0$ where $(2\pi t)^0 e^0 = 1$). The measure convention $p(0, x, y)\,dy = \delta_x(y)$ is not a real-valued function and is excluded from the definition, as documented in the note and docstring; theorems using `transitionDensity` require $t > 0$.
5. **Dependence on arbitrary choices / junk values:** No `Classical.choose`. At $t \le 0$ the definition evaluates to Lean's junk values for `rpow` of a non-positive base and division by `0`, explicitly disclosed in both the Lean docstring and the vault note (`## Behaviour`).

## Mechanical Warnings

`mfg.py coherence` reports no warnings for `Transition-Density`.
