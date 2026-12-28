# Fidelity comparison: Positive-Product-Of-Commuting-Positive

Auditor: claude (Anthropic family), 5 December 2026.

Verdict: PASS. This is Friedman Corollary 6.6.2, that the product of two commuting positive operators is positive. The Lean is true and identical to the challenge.

## Source premises (read before the Lean)

Friedman, *Foundations of Modern Analysis*, §6.6, Corollary 6.6.2, printed p. 222 (scanned p. 222 read in `literature/books/foundations/Friedman1982.pdf`, spread 115).

- $H$ a (complex) Hilbert space, $A$ and $B$ bounded positive operators with $AB = BA$.
- Conclusion: $AB$ is positive. The proof applies Lemma 6.6.1 to $A$ with $A_n$ polynomials in $A$ (so commuting with $B$), then $(ABx,x) = \sum_n (BA_n^2x, x) = \sum_n (BA_nx, A_nx) \ge 0$.
- Positive means $(Ax,x)\ge 0$ for all $x$. In a complex space it implies self-adjointness. Over $\mathbb{R}$, Mathlib adds self-adjointness to the definition, and $AB$ is self-adjoint when $A$, $B$ are self-adjoint and commute.

## Note against source

Same statement over $\mathbb{R}$ or $\mathbb{C}$, with `Commute A B` for $AB = BA$.

## Lean against note

`isPositive_mul_of_commute`: `[RCLike 𝕜]`, `H` a complete inner product space, `A B : H →L[𝕜] H`, `hA`, `hB : IsPositive`, `hAB : Commute A B`, conclusion `(A * B).IsPositive`. `Commute A B` is `A * B = B * A` in the operator algebra. Identical to the challenge (text comparison).

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `𝕜`, `[RCLike 𝕜]` | standing | Friedman works over $\mathbb{C}$; the real case is the same proof |
| `H`, `[NormedAddCommGroup H]`, `[InnerProductSpace 𝕜 H]` | source | Hilbert space |
| `[CompleteSpace H]` | source | Hilbert space is complete |
| `A B : H →L[𝕜] H` | source | bounded operators |
| `hA : A.IsPositive` | source | $A$ positive |
| `hB : B.IsPositive` | source | $B$ positive |
| `hAB : Commute A B` | source | $AB = BA$ |

## Vacuity and junk values

No division or integral. All hypotheses are satisfiable (`A = B = id`, or `A = 0`). The conclusion includes self-adjointness and nonnegativity of the quadratic form, which are both true statements and not junk. The statement uses no project definitions.

## Constants and witnesses

None.
