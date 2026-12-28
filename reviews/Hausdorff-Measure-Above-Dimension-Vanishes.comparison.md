# Fidelity comparison: Hausdorff-Measure-Above-Dimension-Vanishes

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Lean

Source read: Evans and Gariepy, revised edition, Section 2.1, Theorem 2.2 (Properties of Hausdorff measure), part (iii), printed p. 84 (PDF p. 100; offset 16 confirmed). Statement: H^s is identically 0 on R^n for every s > n (s real, as the book's s is a nonnegative real). Book's normalization: H^s built from alpha(s) (diam/2)^s with alpha(s) = pi^{s/2} / Gamma(s/2 + 1). Proof: the unit cube splits into m^n cubes of diameter sqrt(n)/m, giving H^s_{sqrt n / m}(Q) <= alpha(s) n^{s/2} m^{n-s} / 2^s -> 0 when s > n; then countably many unit cubes cover R^n.

## Note Statement versus source

The Statement: for n a natural number and real s with n < s, the unnormalized s-dimensional Hausdorff Borel measure on R^n (Euclidean metric, Borel sigma-algebra) is the zero measure. Normalization: unnormalized gauge (diam)^s (Mathlib's `hausdorffMeasure`, no alpha(s)/2^s). Vanishing is invariant under multiplication by the finite positive constant alpha(s)/2^s, so the statement agrees with the book's. The book's outer measure H^s vanishing on every subset is the same as the Borel measure being zero, because the Lean `Measure` is evaluated on arbitrary sets by its outer measure and the value of the zero measure on any set is 0 (equality of measures gives equality on all sets). Dimension parameter: s real with s > n >= 0, so negative s and s = 0 are excluded automatically; n = 0 (a point) is included and true (s > 0, a point has diameter 0 and 0^s = 0).

Standing: the symbol H^s is not given a formula in the Statement (finding: add the gauge, or a link to a note defining it), but it is a standard named object.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : N | source | Dimension of R^n. |
| s : R | source | Book's dimension parameter (real). |
| h : (n : R) < s | source | Book: s > n. |
| the space EuclideanSpace R (Fin n) with its Borel sigma-algebra | source | The book's R^n with Borel measurability. |
| conclusion: mu_H[s] = 0 as a Measure | source | Book: H^s identically 0 on R^n (all subsets). |

## Constants and witnesses

None.

## My own proof sketch

Cover the unit cube by m^n cubes of diameter sqrt(n)/m; the s-gauge sum is m^n (sqrt n / m)^s = n^{s/2} m^{n-s} -> 0 as m -> infinity since s > n. So the cube has H^s measure 0, and R^n is a countable union of translated unit cubes; subadditivity gives 0. The statement is true.

## Traps

- Junk values: ENNReal rpow only; no division, integral or choice. 0^s = 0 for s > 0 used at n = 0 is correct.
- Vacuity: not vacuous (n < s satisfiable); the conclusion is the genuine zero measure.
- Restriction of class: none.
- Mathlib restatement: YES. The proof is the single term `Real.hausdorffMeasure_of_finrank_lt (by simpa using h)`, i.e. Mathlib's `Real.hausdorffMeasure_of_finrank_lt` (Topology/MetricSpace/HausdorffDimension.lean) specialized to E = EuclideanSpace R (Fin n) with `finrank = n`. The note already carries `restates_mathlib: "Real.hausdorffMeasure_of_finrank_lt"`; the name is correct.
- Fidelity section: accurate.

Verdict: PASS

Reasons: the Lean is exactly Theorem 2.2(iii) in the unnormalized gauge, and the normalization does not affect vanishing. The restates_mathlib marker is correct.
