# Fidelity comparison: Weakly-Tendsto-Prod-Iff

Auditor: claude (Anthropic family), 5 December 2026.

Verdict: PASS. A sequence in $X \times Y$ converges weakly to $z$ iff each coordinate converges weakly. The Lean states exactly that, as an iff, in all real normed spaces.

## Source premises (read before the Lean)

No source prints it (the note says so). Standard fact: $X, Y$ real normed spaces, $X \times Y$ with a product norm (any equivalent one gives the same dual), $(u_n)$ in $X \times Y$, $z \in X \times Y$. Weak convergence in the product is $f(u_n) \to f(z)$ for all $f \in (X\times Y)'$. Truth: ($\Rightarrow$) compose $f_X$ with the projection $\pi_1$, which is continuous. ($\Leftarrow$) $f(p_1,p_2) = f(p_1,0) + f(0,p_2)$ and both pieces are continuous functionals of one variable, so the limits add.

## Note against source

The note states the same iff. Its proof idea is the above.

## Lean against note

`weakly_tendsto_prod_iff` has the product carrying Mathlib's sup norm, `u : ℕ → X × Y`, `z : X × Y`. Left side tests all `StrongDual ℝ (X × Y)`, right side is the conjunction over `StrongDual ℝ X` for `(u n).1` and `StrongDual ℝ Y` for `(u n).2`. It is identical to the challenge (text comparison). The dual does not depend on the equivalent norm chosen.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `X`, `[NormedAddCommGroup X]`, `[NormedSpace ℝ X]` | source | real normed space $X$ |
| `Y`, `[NormedAddCommGroup Y]`, `[NormedSpace ℝ Y]` | source | real normed space $Y$ |
| `u : ℕ → X × Y` | typing | the sequence |
| `z : X × Y` | typing | the limit |
| left side `∀ f : StrongDual ℝ (X × Y), …` | source | weak convergence in the product |
| right side first conjunct, `∀ fx : StrongDual ℝ X, …` | source | weak convergence of the first coordinate |
| right side second conjunct, `∀ fy : StrongDual ℝ Y, …` | source | weak convergence of the second coordinate |

The statement uses no project definitions.

## Vacuity and junk values

No division, integral, or derivative. The equivalence is not vacuous: both sides hold for $u_n = z$ and both can fail. `StrongDual` is the continuous dual, so no junk values enter. Trivial spaces are handled (all sides are true).

## Constants and witnesses

None.
