# Claude audit of Prokhorov-Theorem

## Premises (source first)
Bogachev (2007), Vol. II, Theorem 8.6.2, printed p. 202 (checked in `literature/books/foundations/Bog07-Vol2.txt`). Assumed: X a complete separable metric space; M a family of Borel measures on X. Equivalent: (i) every sequence in M has a weakly convergent subsequence; (ii) M is uniformly tight and uniformly bounded in variation norm. Uniformly tight (Definition 8.6.1, same section): for every ε > 0 there is a compact K with |μ|(X∖K) < ε for all μ ∈ M. Weak convergence: against every bounded continuous function. For probability measures the variation bound is automatic.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| X : Type* | source | the space X |
| [TopologicalSpace X] | typing | the topology carried by the type |
| [PolishSpace X] | source | X complete separable metrizable; all notions in the statement (tightness, the weak topology, compactness) depend only on the topology, so this is the source's hypothesis |
| [MeasurableSpace X] | typing | carrier of the σ-algebra |
| [BorelSpace X] | source | Borel measures |
| S : Set (ProbabilityMeasure X) | source | the family M, here of probability measures (the note's Statement says so; the variation bound in (ii) is then automatic) |

## Source against note
Bogachev's condition (i) is relative sequential compactness of M. For probability measures a weak limit is again a probability measure (test against 1 and against nonnegative functions), so (i) says every sequence of S has a subsequence converging in P(X). Since X is Polish, P(X) with the narrow topology is metrizable (Lévy–Prokhorov metric; Bogachev Theorem 8.9.4(i)), so relative sequential compactness of S is equivalent to compactness of its closure. Tightness with "< ε" versus "≤ ε" is the same family condition. Thus the note's "closure compact iff tight" is equivalent to Bogachev's 8.6.2 for probability measures. Nothing restricted beyond probability measures, which the note states; the note's Fidelity explains the metrizability step.

## Note against Lean (and challenge)
Lean and challenge agree: `IsCompact (closure S) ↔ IsTightMeasureSet {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ S}` with binders as in the table. Mathlib's `IsTightMeasureSet S` is `Tendsto (⨆ μ ∈ S, μ) (cocompact X).smallSets (𝓝 0)`, and `isTightMeasureSet_iff_exists_isCompact_measure_compl_le` shows it is equivalent to: for every ε > 0 there is a compact K with μ(Kᶜ) ≤ ε for all μ ∈ S, the note's definition. The closure is taken in `ProbabilityMeasure X` with its narrow topology, as in the note. The proof equips X with a compatible complete metric and applies Mathlib's two directions.

## Constants and witnesses
None: an equivalence of two qualitative properties of S.

## Junk values and vacuity
No integrals or divisions. Edge case S = ∅: closure ∅ is compact and the empty family is tight, so both sides hold, consistent with the source. The hypotheses are satisfiable (X = ℝ^d), and both sides are genuinely restrictive (for X = ℝ the family {δ_n} is neither).

## Mechanical warnings
`mfg.py coherence` not run (not quick here); the closure contains only Mathlib definitions and no argument-free `Prop`.

## Readability and weak targets
Standard. Both directions of Prokhorov's theorem are stated, so it is not a weakened stand-in.

Verdict: PASS
