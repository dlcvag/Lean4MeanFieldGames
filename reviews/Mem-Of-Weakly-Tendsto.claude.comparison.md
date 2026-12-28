# Fidelity comparison: Mem-Of-Weakly-Tendsto

Auditor: claude (Anthropic family), 5 December 2026.

Verdict: PASS. The Lean is the sequential consequence of Mazur's theorem: a weak sequential limit of points of a norm-closed convex set lies in the set. It is true in every real normed space, and the Lean copies the challenge.

## Source premises (read before the Lean)

No source prints it (the note says so). The standard statement: $E$ a real normed space, $K \subseteq E$ convex and norm-closed, $u_n \in K$ for all $n$, and $f(u_n) \to f(x)$ for every $f \in E'$. Then $x \in K$. No completeness is needed. Sketch of truth: if $x \notin K$, Hahn-Banach separates $x$ from the closed convex $K$ by $f$ with $f(x) > \sup_K f \ge f(u_n)$, so $f(u_n) \to f(x)$ is impossible.

## Note against source

The note's statement is exactly this one. Its proof idea (Mazur tails) is a valid alternative to the separation argument.

## Lean against note

`AnalysisBase.FunctionalAnalysis.mem_of_weakly_tendsto` has `E` a normed group with `NormedSpace ℝ E`, `hK : Convex ℝ K`, `hK_closed : IsClosed K`, `hu : ∀ n, u n ∈ K`, and `hweak`, testing every `StrongDual ℝ E`. The conclusion is `x ∈ K`. I checked by a text comparison that it is identical to the challenge `Challenges.AnalysisBase.FunctionalAnalysis.WeakProduct.mem_of_weakly_tendsto`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `E`, `[NormedAddCommGroup E]`, `[NormedSpace ℝ E]` | source | real normed space, no completeness (not needed) |
| `K : Set E` | typing | carrier of the set |
| `hK : Convex ℝ K` | source | $K$ convex |
| `hK_closed : IsClosed K` | source | $K$ norm-closed |
| `u : ℕ → E` | typing | the sequence |
| `hu : ∀ n, u n ∈ K` | source | $u_n \in K$ |
| `x : E` | typing | the limit point |
| `hweak : ∀ f : StrongDual ℝ E, Tendsto (f ∘ u) atTop (𝓝 (f x))` | source | weak convergence $u_n \rightharpoonup x$ |

The statement uses no project definitions.

## Vacuity and junk values

- No division, integral, or derivative appears.
- Hypotheses are satisfiable (a constant sequence in $K$ with $x$ its value), and a nonconstant example is a weakly convergent sequence in a ball.
- `StrongDual ℝ E` is the true continuous dual, so `hweak` is the real weak convergence, with no junk.
- The empty set case is vacuous since `hu 0` gives a point of $K$.

## Constants and witnesses

None; the conclusion is a membership.
