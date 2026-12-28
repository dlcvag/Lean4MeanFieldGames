# Fidelity comparison: Hausdorff-Measure-Zero-Is-Counting

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Lean

Source read: Evans and Gariepy, revised edition, Section 2.1, Theorem 2.2(i), printed p. 84 (PDF p. 100; offset 16 confirmed). Statement: H^0 is counting measure (on R^n, as outer measures on all subsets). Proof: alpha(0) = 1, so H^0({a}) = 1 for every point, and (i) follows. Book normalization: alpha(s) (diam/2)^s; at s = 0 the constant alpha(0)/2^0 equals 1, so every normalization convention agrees at s = 0 (with the usual convention 0^0 = 1).

## Note Statement versus source

Normalization used by the Statement: the unnormalized gauge (diam)^s, which at s = 0 coincides with the book's. Statement: on an extended metric space with its Borel sigma-algebra, H^0 = counting measure as Borel measures. Dimension parameter: s = 0 exactly; the point is that the gauge of a nonempty set is 1 (convention 0^0 = 1, infinity^0 = 1, the book's). Under 0^0 = 0 the statement would be false (a singleton would have measure 0), so the convention x^0 = 1 is part of the definition of H^0; the Statement does not define H^0 by a formula (finding: add the gauge and the convention). It is the standard H^0 and the book's own use of H^0({a}) = 1 shows the same convention.

Equality as "Borel measures" versus the book's outer measures on all subsets: the Lean statement is an equality of `Measure`s, and a Mathlib `Measure` is evaluated on every set through its outer measure; `hausdorffMeasure_apply` gives the Hausdorff value on arbitrary sets, and count on a non-measurable set is its outer value (cardinality, infinity if infinite). So equality of the two Measures gives mu_H[0] A = card A for every subset A, which is the book's statement; nothing is lost.

Truth in an extended metric space: singletons are closed hence measurable (Mathlib `hausdorffMeasure_zero_singleton`: mu_H[0]{x} = 1), a finite set has measure its cardinality by additivity, an infinite set contains finite subsets of every size so has measure infinity. True.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| X, [EMetricSpace X], [MeasurableSpace X], [BorelSpace X] | ruled | The book is R^n; plan.md section 14 allows general settings in measure theory; the proof above shows the generalization is true. |
| dimension parameter 0 (fixed, not a binder) | source | Book: H^0. |
| conclusion: mu_H[0] = Measure.count | source | Book: H^0 is counting measure; equality as Measures entails equality on all subsets. |

## Constants and witnesses

No constants: both sides are equal as measures; the normalization constant at s = 0 is 1.

## Traps

- Junk values: ENNReal rpow 0^0 = 1 (convention discussed above, matches the book). `Measure.count` on infinite sets is infinity as intended.
- Vacuity: none; the hypotheses are only typeclass assumptions.
- Restriction of the class: none (the Lean is more general in X).
- Mathlib restatement: not a one-lemma restatement. Mathlib has `hausdorffMeasure_zero_singleton` (mu_H[0]{x} = 1) but I found no Mathlib theorem identifying mu_H[0] with `Measure.count` (grep of Hausdorff.lean for count finds nothing relevant). The proof uses `measure_biUnion_finset`, `hausdorffMeasure_zero_singleton`, `count_apply_finite` and an exhaustion by finite subsets: about 20 lines, a project lemma on top of Mathlib.
- Fidelity section: accurate. It states the normalization agreement at s = 0 correctly.

Verdict: PASS

Reasons: the Lean statement is Theorem 2.2(i), generalized to extended metric spaces; the normalization agrees at s = 0 and the Measure equality entails the book's all-subsets statement. Findings to improve the Statement: define H^0 (gauge and convention x^0 = 1).
