# Fidelity comparison: Lusin-Continuous-Approximation

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: the earlier FAIL was that the Lean adds local finiteness and Borel measurability while the Fidelity section said "Exact match"; the Fidelity section now says "Not an exact match: a restricted case of Theorem 1.15" and lists the restrictions, and the ruling of 22 November 2026 exists. The earlier objection no longer stands.

## Source premises (reconstructed before reading the Lean)

Evans and Gariepy, revised edition, Section 1.2, Theorem 1.15 (Approximation by continuous functions), printed p. 22 (PDF 38; offset 16 confirmed at PDF 37 = printed 21), proof by Lusin's Theorem 1.14 and the extension Theorem 1.13. mu a Borel regular measure on R^n, f : R^n -> R^m mu-measurable, A mu-measurable with mu(A) < infinity, epsilon > 0. There is a continuous g : R^n -> R^m with mu of the set of x in A with g(x) != f(x) less than epsilon.

## Binder table (lusin_continuous_approximation)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n m, Euclidean spaces | source | R^n and R^m. |
| mu : Measure, IsLocallyFiniteMeasure mu | ruled | Restriction: the book has only a Borel regular measure. Named in the Statement ("locally finite Borel measure"), the Fidelity section says the book does not assume it, true as written: decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). |
| f, hf : Measurable f | ruled | Restriction to Borel f where the book has mu-measurable f; same decision of 22 November 2026. |
| A, hA : MeasurableSet A | ruled | Restriction to Borel A where the book has mu-measurable A; same decision of 22 November 2026. |
| hmuA : mu A != top | source | mu(A) < infinity. |
| epsilon : ENNReal, hepsilon : 0 < epsilon | ruled | epsilon = infinity is a harmless extension of the book's real epsilon > 0, plan.md section 14 (The setting): any continuous g then works, since mu(A) < top. |
| conclusion: there is g, Continuous g and mu {x in A : g x != f x} < epsilon | source | Theorem 1.15. |

## Truth of the restricted statement (own sketch)

Lusin (the sibling note, a special case of Theorem 1.14) gives a compact K in A with mu(A \ K) < epsilon and f continuous on K. R^m is a Tietze extension space, so f restricted to K extends to a continuous g on R^n (K is closed). Then the set of x in A with g x != f x lies in A \ K, so its measure is < epsilon by monotonicity; with f Borel and g continuous the set is measurable, so no outer-measure subtlety arises.

## Traps

- Junk values: none (measure of a measurable set). Vacuity: the conclusion demands a globally continuous g. Mathlib restatement: no (combines the sibling theorem with Tietze extension).
- Dependency: an immediate corollary of [[Lusin-Theorem]]; it inherits the same restrictions, which the Fidelity section names.

Verdict: PASS

Reasons: all stepping-stone conditions hold (restrictions named in the Statement and Fidelity section, the Statement is true, and it is called a restricted case of Theorem 1.15). Findings, not blockers: write "Borel measurable" explicitly in the Statement; the alias "Evans-Gariepy Theorem 1.15" suggests the full theorem; the inventory row of Theorem 1.15 stays open per the ruling.
