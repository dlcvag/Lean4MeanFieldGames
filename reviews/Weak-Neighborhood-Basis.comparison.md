# Fidelity comparison: Weak-Neighborhood-Basis

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the note's Lean or challenge)

Source read: Brezis (2011), Section 3.2, Proposition 3.4, printed p. 57 (PDF p. 72). Setting: E is a Banach space (the section's standing assumption); the weak topology sigma(E, E') is the coarsest topology making every functional phi_f (f in E') continuous. Fix x0 in E. For eps > 0 and a finite set {f_1, ..., f_k} in E', the set V = {x : |<f_i, x - x0>| < eps for all i} is a neighborhood of x0 in sigma(E, E'), and as eps, k and the f_i vary these sets form a basis of neighborhoods of x0. The proof is: V is a finite intersection of preimages of open intervals; conversely any neighborhood contains such a finite intersection by the construction of Section 3.1. Completeness is never used.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*} [NormedAddCommGroup E]` | ruled | Book: Banach. Normed is more general (plan.md section 14). Sketch below. |
| `[NormedSpace ℝ E]` | source | Real scalars. |
| `x₀ : E` | source | The point x0. |
| index set `Finset (StrongDual ℝ E) × ℝ` with predicate `0 < p.2` | source | Finite sets of functionals and eps > 0. The Lean allows the empty finite set, giving V = E; this is a neighborhood of x0 and does not change the basis property. The book says "finite set {f_1, ..., f_k}", with k >= 1 implicit. |
| basic sets `{y ∣ ∀ f ∈ p.1, ∣f ((toWeakSpace ℝ E).symm y - x₀)∣ < p.2}` | source | V(S, eps) of the book, with y read in E through `(toWeakSpace ℝ E).symm`. |
| conclusion `(nhds (toWeakSpace ℝ E x₀)).HasBasis ...` | source | Basis of neighborhoods of x0 for sigma(E, E'). `WeakSpace ℝ E` is Mathlib's sigma(E, E'). |

Constants and witnesses: none.

## Own proof sketch for the normed-space generalization

The weak topology is the initial topology for the evaluation maps y -> f(y), f in E'. In such a topology, a neighborhood base at x0 is given by finite intersections of preimages of intervals around f(x0): this is Brezis's own summary on printed p. 56. For the weak topology these are the sets V(S, eps) after replacing the intervals by (f(x0) - eps, f(x0) + eps) with a common eps (take the minimum over the finite set). No norm and no completeness is involved.

## Traps

- Junk values: none; no division, integral or `sSup`.
- Vacuity: E = R with S = {id}: V is an interval. The statement is not vacuous.
- Restriction of class: none. All x0, all normed E.
- Topology check: the point is `toWeakSpace ℝ E x₀` and the filter is the neighborhood filter of the weak topology, not the norm topology; the correct one.
- Stand-alone Statement: E^*, sigma(E, E^*), the sets V(S, eps) and "basis of neighborhoods" are defined or standard. The Statement writes E^* for the dual, which is fine.
- Why-it-matters remark: "weakly open sets around x0 contain x0 + intersection of kernels" is true in any space; the remark "when E is infinite-dimensional" only says when the consequence is interesting. No error.
- Mathlib restatement: yes. The Lean proof is `hasBasis_nhds_weakBilin` (`LinearMap.weakBilin_withSeminorms`, `WithSeminorms.hasBasis_ball`, `Seminorm.ball_finset_sup_eq_iInter`), i.e. one or two Mathlib lemmas plus a set reshaping. The note should carry `restates_mathlib` naming `WithSeminorms.hasBasis_ball` with `LinearMap.weakBilin_withSeminorms`.

Verdict: PASS

Reasons: the Lean states Proposition 3.4 exactly, for real normed spaces, which is true by the sketch. No extra hypothesis. The only difference from the book is the permitted generalization from Banach to normed and the harmless inclusion of the empty finite set.
