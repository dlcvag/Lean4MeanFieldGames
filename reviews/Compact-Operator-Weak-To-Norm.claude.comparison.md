# Compact-Operator-Weak-To-Norm: Claude audit

Verdict: PASS. The Lean, the challenge and the note state Friedman's Theorem 5.1.1 for normed spaces over R or C, Friedman's own scalar field. Weak convergence is spelled out against the whole continuous dual. Compactness is Mathlib's `IsCompactOperator`, which for a continuous linear map between normed spaces is Friedman's "maps bounded sets into compact sets". No completeness is added, and Friedman assumes none.

## Premises from the source (read before the Lean)

Source: Friedman, *Foundations of Modern Analysis* (1982), `literature/books/foundations/Friedman1982.pdf`, printed p. 186 (PDF p. 97).

- Standing convention (Section 4.1, p. 123): scalars F = R or C.
- Definition (Section 5.1, p. 186): X and Y are normed linear spaces. T ∈ ℬ(X, Y), a bounded linear operator, is completely continuous (compact) if it maps bounded sets of X into compact sets of Y, which is equivalent to mapping them onto relatively compact sets.
- Definition 4.10.2 (p. 161): x_n converges weakly to x if lim x*(x_n) = x*(x) for every x* ∈ X*.
- Theorem 5.1.1: a completely continuous linear operator maps weakly convergent sequences into convergent sequences. Its proof shows that the limit of {Tx_n} is Tx_0, where x_0 is the weak limit. Quantified over every weakly convergent sequence and its weak limit. No completeness is assumed.

## Note against source

The Statement has T compact, continuous and linear, X and Y normed over 𝕂 ∈ {R, C}, x_n ⇀ x_0 tested on all f ∈ X*, and concludes Tx_n → Tx_0 in norm. This is Theorem 5.1.1 with the limit made explicit, as Friedman's proof gives it. Nothing is restricted or lost.

## Note against Lean

- `T : X →L[𝕜] Y` is a bounded linear operator, which is ℬ(X, Y).
- `hT : IsCompactOperator ⇑T`: Mathlib's definition is that there is a compact K with T⁻¹(K) a neighbourhood of 0. For a linear map between normed spaces this is equivalent to the image of the unit ball, and so of every bounded set, being relatively compact. That is Friedman's definition.
- `hweak : ∀ f : StrongDual 𝕜 X, Tendsto (fun n => f (x n)) atTop (𝓝 (f x₀))` is weak convergence to x₀ (Def. 4.10.2).
- The conclusion `Tendsto (fun n => T (x n)) atTop (𝓝 (T x₀))` is norm convergence to Tx₀.
- The challenge `CompactComplements.lean` has the identical signature.

## Binders and hypotheses

| Binder or hypothesis | Classification | Where / reason |
|---|---|---|
| `𝕜`, `[RCLike 𝕜]` | standing | Friedman's F = R or C (Sec. 4.1, p. 123) |
| `X`, `Y`, `[NormedAddCommGroup _]`, `[NormedSpace 𝕜 _]` | source | "X, Y normed linear spaces" (Sec. 5.1) |
| `T : X →L[𝕜] Y` | source | T ∈ ℬ(X, Y) |
| `hT : IsCompactOperator ⇑T` | source | Completely continuous (definition, Sec. 5.1) |
| `x : ℕ → X`, `x₀ : X` | source | The weakly convergent sequence and its weak limit |
| `hweak` | source | Weak convergence, Def. 4.10.2 |

## Vacuity, junk values, readability

- The hypotheses are satisfiable, for example by a constant sequence with any compact T.
- There are no junk values: no division, integral, derivative or choice in the statement.
- Readable.

## Constants and witnesses

There are none. The norm limit is the explicit Tx₀, as in Friedman's proof.
