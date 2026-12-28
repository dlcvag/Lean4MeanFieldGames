# Fidelity comparison: Weak-Star-Neighborhood-Basis

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the note's Lean or challenge)

Source read: Brezis (2011), Section 3.4, Proposition 3.12, printed p. 63 (PDF p. 78), with the definition of sigma(E', E) on printed p. 62. Setting: E is a Banach space; the weak-star topology sigma(E', E) is the coarsest topology on E' making every map f -> <f, x>, x in E, continuous. Fix f0 in E'. For eps > 0 and a finite set {x_1, ..., x_k} in E, the set V = {f in E' : |<f - f0, x_i>| < eps for all i} is a neighborhood of f0 in sigma(E', E), and these sets form a basis of neighborhoods of f0. The proof is "the same as for Proposition 3.4". Completeness of E is not used.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*} [NormedAddCommGroup E]` | ruled | Book: Banach. Normed is more general (plan.md section 14). Sketch below. |
| `[NormedSpace ℝ E]` | source | Real scalars. |
| `f₀ : WeakDual ℝ E` | source | The point f0 in E', carried with the weak-star topology (Mathlib's `WeakDual ℝ E`). |
| index set `Finset E × ℝ`, predicate `0 < p.2` | source | Finite sets of vectors and eps > 0. As for Proposition 3.4, the empty finite set is allowed in the Lean (V = E'), which is harmless. |
| basic sets `{f ∣ ∀ x ∈ p.1, ∣(f - f₀) x∣ < p.2}` | source | V(x_1, ..., x_k; eps). |
| conclusion `(nhds f₀).HasBasis ...` | source | Basis of neighborhoods of f0 for sigma(E', E). |

Constants and witnesses: none.

## Own proof sketch for the normed-space generalization

`WeakDual ℝ E` carries the initial topology for the evaluations f -> f(x), x in E, with no use of the norm on E. A neighborhood basis in an initial topology for a family of real-valued maps is given by finite intersections of preimages of intervals around the value at f0; merging the radii by a minimum gives V(S, eps). The norm and completeness of E play no role.

## Traps

- Junk values: none.
- Topology check: the topology is weak-star on E', not the weak topology sigma(E', E''). The type `WeakDual ℝ E` is the weak-star one, which is what the book's Proposition 3.12 is about. Subtraction `f - f₀` inside `WeakDual` and application to x give f(x) - f0(x), as in the book.
- Vacuity: E = R, f0 = 0: V = interval. Not vacuous.
- Restriction of class: none.
- Stand-alone Statement: E^*, the weak-star topology and the sets V(S, eps) are defined. Fine.
- Mathlib restatement: yes. The proof is `hasBasis_nhds_weakBilin (topDualPairing ℝ E) f₀`, i.e. `LinearMap.weakBilin_withSeminorms` and `WithSeminorms.hasBasis_ball` (and `Seminorm.ball_finset_sup_eq_iInter`). The note should carry `restates_mathlib` naming `WithSeminorms.hasBasis_ball`.

Verdict: PASS

Reasons: exact match with Brezis Prop. 3.12 for real normed spaces. No hypothesis added, nothing omitted.
