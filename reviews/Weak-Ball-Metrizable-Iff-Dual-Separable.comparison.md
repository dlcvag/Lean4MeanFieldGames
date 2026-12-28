# Fidelity comparison: Weak-Ball-Metrizable-Iff-Dual-Separable

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the note's Lean or challenge)

Source read: Brezis (2011), Section 3.6, Theorem 3.29, printed p. 74 (PDF p. 89), with the end of the proof of Theorem 3.28 on p. 75, and Exercise 3.24, printed p. 85 (PDF p. 100). Standing setting of Chapter 3: E is a Banach space. B_E is the closed unit ball of E with the weak topology sigma(E, E'). Theorem 3.29: if E' is separable then B_E is metrizable for sigma(E, E'). Conversely, if B_E is metrizable for sigma(E, E') then E' is separable. The proof of the first part reduces to Theorem 3.28 (B_E'' weak-star metrizable when E' is separable) applied to E' and the canonical embedding of E into E''. The converse is sketched in Exercise 3.24: a countable family D of functionals controls a countable neighborhood base at 0, and then Goldstine-type density and Hahn-Banach show that the span of D is dense in E'. Both directions are therefore in the book, one proved in the text and one left as an exercise with a detailed outline.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*} [NormedAddCommGroup E]` | ruled | Book: Banach space. Normed space is more general (plan.md section 14). Sketch below. |
| `[NormedSpace ℝ E]` | source | Real scalars. |
| LHS `MetrizableSpace ↑((toWeakSpace ℝ E).symm ⁻¹' closedBall 0 1)` | source | B_E with the subspace topology of the weak topology `WeakSpace ℝ E` (sigma(E, E')). |
| RHS `SeparableSpace (StrongDual ℝ E)` | source | E' separable for its norm topology. |
| both directions of the `↔` | source | Theorem 3.29 states both. |

Constants and witnesses: none; the conclusion is an equivalence of properties.

## Own proof sketch for the normed-space generalization

(Separable dual implies metrizable ball.) E' is a normed space, always complete, and separable by hypothesis. The canonical map J : E -> E'' is an isometry, and the weak topology sigma(E, E') is exactly the topology induced from the weak-star topology sigma(E'', E') through J, because both are initial topologies for the maps x -> f(x), f in E'. By Theorem 3.28 for the Banach space E', the ball B_E'' is weak-star metrizable. A subspace of a metrizable space is metrizable, and J maps B_E into B_E''. Completeness of E is not used. (Metrizable ball implies separable dual.) Take a countable neighborhood base at 0 in B_E consisting of sets {x in B_E : |f(x)| < eps_n for f in Phi_n} with Phi_n finite; D is the union of the Phi_n. If the closed span of D were not all of E', Hahn-Banach in E' would give xi in E'' of norm 1 vanishing on D and with xi(f0) > 1 for some f0 in E'. Goldstine's theorem (J(B_E) is weak-star dense in B_E'', true for any normed space, proved by Helly's lemma) lets us approximate xi by points of B_E, which then lie in all the V_n and so give a contradiction with metrizability at 0 (the book's Exercise 3.24, steps 1-5). So E' is the closed span of a countable set, hence separable. No completeness of E is needed.

## Traps

- Junk values: none. `MetrizableSpace` and `SeparableSpace` are Props about topologies; no sums, no `sSup`.
- Topology check: the closure/topology is the right one: the ball is taken in `WeakSpace ℝ E` (weak topology) and the dual in the norm topology, matching the book. The weak-star topology is not mixed in.
- Vacuity: E = R: both sides true. E = l^1 (dual l^infinity not separable): ball not weakly metrizable, so both sides false; the equivalence is not vacuous.
- Restriction of class: none. Both directions are formalized, for all real normed spaces.
- Stand-alone Statement: B_E, sigma(E, E'), "metrizable" and "separable" are standard; the note uses the closed unit ball and says "equipped with the weak topology". Fine.
- Fidelity section accuracy: it says that Theorem 3.29 is the "reverse direction" and Exercise 3.24 the "forward direction" of the biconditional as written in the note (metrizable if and only if dual separable). That is consistent with the printed source, though Theorem 3.29 itself also states the converse and the exercise supplies its proof. No error.
- Mathlib restatement: no. The proof is about 150 lines and uses Hahn-Banach and Goldstine, with Mathlib's `WeakDual.metrizable_of_isCompact` for one direction; not one or two lemmas.

Verdict: PASS

Reasons: the Lean states Theorem 3.29 including its converse, for real normed spaces, which I have proved to be true. The note is faithful to the source and no hypothesis is added.
