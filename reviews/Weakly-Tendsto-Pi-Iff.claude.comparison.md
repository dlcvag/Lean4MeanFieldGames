# Fidelity comparison: Weakly-Tendsto-Pi-Iff

Auditor: claude (Anthropic family), 5 December 2026.

Verdict: PASS. A sequence in a finite product $\prod_{i \in I} X_i$ converges weakly iff each coordinate converges weakly. The Lean states it as an iff, with `[Fintype ι]`, and it is true.

## Source premises (read before the Lean)

No source prints it (the note says so). Standard fact: $I$ a finite index set, $X_i$ real normed spaces, the product with the sup norm (the dual is the same for any equivalent norm), $(u_n)$, $z$ in the product. Weak convergence is $f(u_n) \to f(z)$ for every continuous linear $f$ on the product. Truth: ($\Rightarrow$) compose $f_i$ with the continuous projection onto coordinate $i$. ($\Leftarrow$) $f(v) = \sum_{i} f(\iota_i v(i))$ with the continuous inclusions $\iota_i$, a finite sum of convergent sequences. When $I$ is empty the product is the zero space and both sides hold.

## Note against source

The note's statement is the same iff, and it records the empty-index case.

## Lean against note

`weakly_tendsto_pi_iff` has `ι` with `[Fintype ι]`, `X : ι → Type*` with normed-group and `NormedSpace ℝ` instances, `u : ℕ → ∀ i, X i`, `z : ∀ i, X i`. The left side tests all `StrongDual ℝ (∀ i, X i)`, the right side is `∀ i (fi : StrongDual ℝ (X i)), …` for `u n i` and `z i`. It is identical to the challenge (text comparison; the challenge only adds a linter option). Finiteness is needed for the Pi norm to be a sup over finitely many and for the sum decomposition.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `ι`, `[Fintype ι]` | source | finite index set $I$ |
| `X : ι → Type*` with `[∀ i, NormedAddCommGroup (X i)]`, `[∀ i, NormedSpace ℝ (X i)]` | source | real normed spaces $X_i$ |
| `u : ℕ → ∀ i, X i` | typing | the sequence |
| `z : ∀ i, X i` | typing | the limit |
| left side `∀ f : StrongDual ℝ (∀ i, X i), …` | source | weak convergence in the product |
| right side `∀ i (fi : StrongDual ℝ (X i)), …` | source | coordinatewise weak convergence |

The statement uses no project definitions.

## Vacuity and junk values

No division, integral, or derivative. The empty `ι` case is true on both sides, as the note says, and not a defect. `StrongDual` is the genuine continuous dual, so there are no junk values.

## Constants and witnesses

None.
