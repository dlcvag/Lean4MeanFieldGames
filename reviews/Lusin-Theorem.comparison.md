# Fidelity comparison: Lusin-Theorem

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: the earlier FAIL was that the Lean adds local finiteness and Borel measurability while the Fidelity section said "exact match"; the Fidelity section now says "Not an exact match: a restricted case" and lists the three restrictions, and the ruling of 22 November 2026 exists. The earlier objection no longer stands.

## Source premises (reconstructed before reading the Lean)

Evans and Gariepy, revised edition, Section 1.2, Theorem 1.14 (Lusin's Theorem), printed p. 21 (PDF 37, read; offset 16 confirmed). mu a Borel regular measure on R^n (no local finiteness), f : R^n -> R^m mu-measurable, A mu-measurable with mu(A) < infinity, epsilon > 0. There is a compact K in A with (i) mu(A - K) < epsilon and (ii) f restricted to K continuous.

## Binder table (lusin_theorem)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n m, EuclideanSpace R (Fin n), EuclideanSpace R (Fin m) | source | R^n and R^m. |
| mu : Measure, IsLocallyFiniteMeasure mu | ruled | Restriction: the book assumes only a Borel regular measure (counterexample to equality of classes: counting measure on R^n with A a point). Named in the Statement ("locally finite Borel measure"), the Fidelity section says the book does not assume it, the Statement is true as written: decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). |
| f, hf : Measurable f | ruled | Restriction: the book has mu-measurable f (a Lebesgue-measurable non-Borel indicator is covered by the book, not here). Named in the Fidelity section, the Statement is true as written: decision of 22 November 2026 (as above). |
| A, hA : MeasurableSet A | ruled | Restriction: the book has mu-measurable A. Same decision of 22 November 2026. |
| hmuA : mu A != top | source | mu(A) < infinity. |
| epsilon : ENNReal, hepsilon : 0 < epsilon | ruled | The book has a real epsilon > 0; epsilon = infinity is a harmless extension, plan.md section 14 (The setting): for epsilon = top take K = empty, then mu(A - K) = mu(A) < top and f is continuous on the empty set. |
| conclusion: K subset A, IsCompact K, mu (A \ K) < epsilon, ContinuousOn f K | source | Theorem 1.14 (i) and (ii); K depends on mu, f, A, epsilon, as in the book. |

## Truth of the restricted statement (own sketch)

Every instance of the Lean statement is an instance of Theorem 1.14: a locally finite Borel measure on R^n is Borel regular (locally finite Borel measures on R^n are regular), a Borel function and a Borel set are mu-measurable. So the Statement as written is a special case of a true theorem. Statement reading: "measurable" in the Statement means Borel measurable, as the Fidelity section says; read as mu-measurable, the Statement is still true (Theorem 1.14 itself), so no reading makes it false.

## Traps

- Junk values: mu (A \ K) is the measure of a measurable set; no integral or fderiv. epsilon = top handled above.
- Vacuity: hypotheses satisfiable; the conclusion is nontrivial.
- Mathlib restatement: no (Mathlib has no Lusin theorem; the proof is bespoke, using `MeasurableSet.exists_isCompact_sdiff_lt`).

Verdict: PASS

Reasons: all stepping-stone conditions hold (the restrictions are named in the Statement and the Fidelity section, the Statement is true, and Fidelity says it is a restricted case of Theorem 1.14). Findings, not blockers: write "Borel measurable" in the Statement for f and A; the alias "Evans-Gariepy Theorem 1.14" suggests the full theorem; the inventory row of Theorem 1.14 stays open per the ruling. Unrestricted fix, if wanted later: drop local finiteness and use `AEMeasurable f mu` and `NullMeasurableSet A mu`.
