# Fidelity comparison: Positive-Operator-Series-Of-Squares

Auditor: claude (Anthropic family), 5 December 2026.

Verdict: PASS. This is Friedman Lemma 6.6.1, stated over `RCLike 𝕜` with real polynomials. The Lean states strong convergence of $\sum_{n<N} p_n(A)^2$ to $A$, and the statement is not trivial, since a single square of a polynomial in $A$ is not $A$ in general.

## Source premises (read before the Lean)

Friedman, *Foundations of Modern Analysis*, §6.6, Lemma 6.6.1, printed pp. 221-222 (I read the scanned p. 222 in `literature/books/foundations/Friedman1982.pdf`, spread 115).

- $H$ is a Hilbert space (Friedman's is complex) and $A$ is a bounded positive operator.
- Conclusion: there are bounded operators $A_n$, each of the form (real polynomial in $A$), with $\sum_n A_n^2$ strongly convergent to $A$, that is $Ax = \sum_{n=1}^\infty A_n^2 x$ for every $x \in H$. The proof takes $B_1 = A/\|A\|$, $B_{n+1} = B_n - B_n^2$ and $A_n = \sqrt{\|A\|}\, B_n$, which are real polynomials in $A$. The case $A = 0$ is excluded ("we may assume $A \ne 0$") and is trivial.
- Positive: $(Ax,x) \ge 0$ for all $x$, which in a complex space forces self-adjointness.

## Note against source

The note states the same with indexing from 0, and over $\mathbb{R}$ or $\mathbb{C}$, with $p_n \in \mathbb{R}[X]$. The proof idea matches Friedman's. Over $\mathbb{R}$, positive includes self-adjoint by Mathlib's definition, which is the standard convention (the proof requires it).

## Lean against note

`exists_real_polynomial_tendsto_sum_sq`: `[RCLike 𝕜]`, `H` a complete inner product space over `𝕜`, `A : H →L[𝕜] H`, `hA : A.IsPositive` (Mathlib: self-adjoint and $0 \le \operatorname{re}\langle Ax,x\rangle$). Conclusion `∃ p : ℕ → ℝ[X], ∀ x, Tendsto (fun N => ∑ n ∈ range N, (aeval A ((p n).map (algebraMap ℝ 𝕜)) ^ 2) x) atTop (𝓝 (A x))`. The order of quantifiers is right: $p$ depends on $A$ only, not on $x$, which matches Friedman. Squares are operator squares, applied to $x$. I compared to the challenge `PositiveOperators.exists_real_polynomial_tendsto_sum_sq`, and they are identical.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `𝕜`, `[RCLike 𝕜]` | standing | Friedman works over $\mathbb{C}$; $\mathbb{R}$ is the same proof (generalization of the setting, with the same proof) |
| `H`, `[NormedAddCommGroup H]`, `[InnerProductSpace 𝕜 H]` | source | Hilbert space |
| `[CompleteSpace H]` | source | Hilbert space is complete |
| `A : H →L[𝕜] H` | source | bounded operator |
| `hA : A.IsPositive` | source | $A$ positive |
| `p : ℕ → ℝ[X]` (existential) | source | real polynomials, the $A_n$ |
| `x : H` (universal) | source | strong convergence, for each $x$ |

## Vacuity and junk values

- No division or integral. `aeval A (map …)` is the genuine polynomial evaluation in the algebra `H →L[𝕜] H`, and the square is the algebra power.
- The sum is over `range N`, a genuine finite sum, and the limit `𝓝 (A x)` is the norm topology, which is Friedman's strong convergence.
- `H` trivial or `A = 0` are handled by `p = 0`.
- Hypotheses are satisfiable (`A = 0`, or `A = id`). A short argument shows the conclusion is nontrivial: for $A = \mathrm{id}$ with $H \ne 0$, $p_0^2 + \dots$ is a polynomial series in a scalar that must sum to 1.

## Constants and witnesses

$p$ depends on $A$ only, as in the source. There are no constants.
