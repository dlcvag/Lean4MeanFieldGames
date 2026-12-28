# Fidelity comparison: Region-Under-Graph-Null-Measurable

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Lean

Source read: Evans and Gariepy, revised edition, Section 2.2 (Isodiametric inequality, H^n = L^n), Lemma 2.3, printed p. 87 (PDF p. 103; offset 16 confirmed in Chapter 2). Premises: f : R^n -> [0, infinity] is L^n-measurable (Lebesgue measurable). Conclusion: the region under the graph A = {(x, y) : x in R^n, y in R, 0 <= y <= f(x)} is L^{n+1}-measurable. Book's proof: g(x, y) = f(x) - y is L^{n+1}-measurable, and A = {y >= 0} intersect {g >= 0}. Here L^n is the outer measure on all subsets, defined as the n-fold product of L^1; "measurable" means Caratheodory-measurable, i.e. in the Lebesgue sigma-algebra.

## Note Statement versus source

Normalization: no Hausdorff measure is involved. The Statement: f : R^n -> [0, infinity] almost-everywhere measurable with respect to L^n; the set {(x, y) : 0 <= y and y <= f(x)} (with y embedded into [0, infinity], f(x) = infinity allowed) is null-measurable for L^n tensor L^1 on R^n x R, i.e. differs from a Borel set by a null set.

Identifications: (a) "L^n-measurable function into [0, infinity]" = "AEMeasurable w.r.t. volume on R^n" (Lebesgue measure is sigma-finite; a function is Lebesgue measurable iff it agrees a.e. with a Borel function). (b) "L^{n+1}-measurable" = `NullMeasurableSet` for `volume` on `EuclideanSpace R (Fin n) x R`, which is the product Lebesgue measure; Lebesgue measure on R^{n+1} is the completion of the Borel product measure, and the Borel sigma-algebra of the product is the product of Borel sigma-algebras (second-countable). So the Lean statement is the book's; the note explains this.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : N, EuclideanSpace R (Fin n) | source | R^n. |
| f : EuclideanSpace R (Fin n) -> ENNReal | source | Book: f : R^n -> [0, infinity]. |
| hf : AEMeasurable f volume | source | Book: f is L^n-measurable (equivalent, identification (a)). |
| the set {p ∣ 0 <= p.2 and ofReal p.2 <= f p.1} | source | Book: {0 <= y <= f(x)}; `ofReal y <= f x` with 0 <= y is y <= f(x) in [0, infinity], and infinity allowed. The `0 <= p.2` conjunct is needed since `ofReal` of a negative number is 0. |
| conclusion: NullMeasurableSet (that set) volume on the product | source | Book: A is L^{n+1}-measurable (identification (b)). |

## Constants and witnesses

None.

## My own proof sketch

Choose a Borel function g equal to f a.e.; {(x, y) : 0 <= y <= g(x)} is Borel (preimage of closed conditions under measurable maps). The projection to R^n is quasi-measure-preserving for the product Lebesgue measure, so f(x) = g(x) holds for a.e. (x, y); hence the two regions differ by a null set and A is null-measurable. True (this is the Lean proof, with `Measure.quasiMeasurePreserving_fst`).

## Traps

- Junk values: `ENNReal.ofReal` truncates negatives to 0, neutralized by the conjunct `0 <= p.2`; f = infinity is correct. No integral/division.
- Vacuity: none; the conclusion is a genuine measurability statement.
- Restriction of class: none (full [0, infinity]-valued f).
- Mathlib restatement: not a one-lemma restatement. Mathlib has `nullMeasurableSet_region_between_cc` etc. for real-valued functions between two bounds, not for ENNReal-valued f with the `ofReal` comparison; the proof here is 12 lines combining `measurableSet_le`, `NullMeasurableSet.congr`, `Measure.quasiMeasurePreserving_fst`.
- Fidelity section: accurate (the explanation of completed Lebesgue sigma-algebra is correct). The note's "Why it matters" mention of the isodiametric inequality matches the book's Section 2.2.
- Statement stand-alone: all symbols defined; "null-measurable" defined in the Statement.

Verdict: PASS

Reasons: the Lean is Lemma 2.3 with the standard identifications of Lebesgue measurability with `AEMeasurable` and `NullMeasurableSet` for `volume`; hypotheses and conclusion agree, with f = infinity allowed, and I checked the proof idea.
