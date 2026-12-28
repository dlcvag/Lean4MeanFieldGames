# Hilbert-Reflexive-Weakly-SeqCompact: Claude audit

Verdict: PASS. The Lean states the three parts of Friedman's Corollary 6.2.6, each written out with Friedman's sequential definitions from Definition 4.10.2: reflexive, weakly complete, and weakly (sequentially) compact iff bounded and weakly closed. The Hilbert space is over R or C. Friedman states Chapter 6 over C and says Sections 6.1–6.4 extend to R, and the note's Fidelity records this.

## Premises from the source (read before the Lean)

Source: Friedman, *Foundations of Modern Analysis* (1982), `literature/books/foundations/Friedman1982.pdf`: Corollary 6.2.6, printed p. 207 (PDF p. 107); Definition 4.10.2, p. 161; Theorems 4.10.8–4.10.9, p. 163 (PDF pp. 84–85); Definition 6.1.1, p. 201 (PDF p. 104).

- Definition 6.1.1: a Hilbert space is a complex inner product space that is complete. "Many of the results—in particular, all the results of Sections 6.1 through 6.4—extend ... to real Hilbert spaces."
- Reflexive (p. 160): κ(X) = X**, where κ is the natural embedding.
- Definition 4.10.2: x_n ⇀ x iff x*(x_n) → x*(x) for all x* ∈ X*. Weak Cauchy means {x*(x_n)} is Cauchy for every x*. Weakly complete means every weak Cauchy sequence has a weak limit. K is weakly sequentially compact if every sequence in K has a subsequence converging weakly to a point of K. K is weakly closed if the weak limit of every weakly convergent sequence in K lies in K.
- Corollary 6.2.6: a Hilbert space H is reflexive, so H is weakly complete, and a set in H is weakly compact iff it is bounded and weakly closed. "Weakly compact" here is Theorem 4.10.8's "weakly sequentially compact". Quantified over all subsets.

## Note against source

The Statement gives (1) reflexive, (2) weakly sequentially complete, and (3) for every K: weakly sequentially compact iff bounded and weakly sequentially closed. The definitions are spelled out as Friedman's. It covers 𝕂 ∈ {R, C}, which the source allows.

## Note against Lean

- `Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 H)` is κ(H) = H**.
- The second conjunct: every u with `CauchySeq (f ∘ u)` for all f ∈ H* has an x with f(u n) → f(x) for all f. That is weak completeness.
- The third conjunct, left side: every sequence in K has an x ∈ K and a StrictMono φ with u ∘ φ ⇀ x. That is weakly sequentially compact.
- The third conjunct, right side: `Bornology.IsBounded K` (norm-bounded), and every sequence in K converging weakly to x has x ∈ K. That is weakly closed.
- `StrongDual 𝕜 H` is the norm dual H*.
- The challenge `SeparableHilbert.lean` has the identical statement.

## Binders and hypotheses

| Binder or hypothesis | Classification | Where / reason |
|---|---|---|
| `𝕜`, `[RCLike 𝕜]` | source | Def. 6.1.1: complex, with the stated extension to real (p. 201) |
| `H`, `[NormedAddCommGroup H]` | typing | carrier |
| `[InnerProductSpace 𝕜 H]` | source | scalar product |
| `[CompleteSpace H]` | source | Def. 6.1.1 (v), completeness |
| `K : Set H` (universally quantified in part 3) | source | "a set in H" |
| `u`, `x`, `φ`, `f` (inner quantifiers) | source | Def. 4.10.2 |

## Vacuity, junk values, readability

- No hypotheses beyond the setting.
- No junk values.
- Readable: each clause is a standard sequential definition.

## Constants and witnesses

The weak limit x and subsequence φ depend on the sequence, as in Friedman.
