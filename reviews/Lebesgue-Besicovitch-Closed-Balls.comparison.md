# Fidelity comparison: Lebesgue-Besicovitch-Closed-Balls

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: only the label `restates_mathlib: VitaliFamily.ae_tendsto_average` was added; the earlier PASS stands and the label checks out.

## Source premises (reconstructed before reading the Lean)

Evans and Gariepy, revised edition, Section 1.7.1, Theorem 1.32 (Lebesgue-Besicovitch Differentiation Theorem), printed p. 53 (PDF 69, read; offset 16 confirmed). mu a Radon measure on R^n (Borel regular outer measure, finite on compacts), f in L^1_loc(R^n, mu) (mu-measurable, [-infinity, infinity]-valued, summable on compacts). Then the average of f over B(x, r) tends to f(x) as r -> 0 for mu-a.e. x. The average is defined when 0 < mu(E) < infinity (the notation just before the theorem). B(x, r) is the closed ball.

## Binder table (ae_tendsto_average_closedBall)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n, EuclideanSpace R (Fin n) | source | R^n with the Euclidean norm. |
| mu : Measure, IsLocallyFiniteMeasure mu | ruled | A Radon outer measure is identified with a Borel measure finite on compacts; on R^n every locally finite Borel measure is regular (second countable, locally compact), and its outer-measure extension is Radon; null sets agree up to completion. Plan.md section 14 (The setting); proof sketch in this sentence. |
| f : EuclideanSpace R (Fin n) -> R | ruled | The book's f may take values in [-infinity, infinity]; a locally summable f is finite mu-a.e., and both the averages and the conclusion for mu-a.e. x are unchanged by modifying f on a mu-null set. Plan.md section 14 (The setting); proof sketch in this sentence. |
| hf : LocallyIntegrable f mu | source | f in L^1_loc(mu), including a.e. strong measurability. |
| conclusion: for mu-a.e. x, the average over closedBall x r tends to f x along r -> 0 within the positive reals | source | The book's limit; the filter nhdsWithin 0 (Ioi 0) is r -> 0+. |

No constants.

## Traps

- Junk values: the Lean average is the inverse of the real measure of the ball times the integral, so it is junk where the measure of the ball is 0 or the integrand is not integrable. The Statement states the convention (ratio 0 when the measure is 0 or infinity). Local finiteness makes the measure finite; the set of x having a ball of measure 0 is a union of open null sets, hence null (Lindelof), so the convention affects only a null set of x; local integrability makes the integral genuine on balls. The statement is true as written.
- Closed versus open ball: closed in book and Lean.
- Vacuity: none.

## restates_mathlib check

The proof (lean/AnalysisBase/Lp/LebesgueBesicovitch.lean lines 43 to 44) is `(Besicovitch.vitaliFamily mu).ae_tendsto_average hf` (Mathlib/MeasureTheory/Covering/Differentiation.lean line 856: for a Vitali family v and locally integrable f, for almost every x, the averages of f over the sets of v shrinking to x tend to f x) composed with `Besicovitch.tendsto_filterAt` (closed balls shrinking to x belong to the Vitali filter as r -> 0+, Besicovitch.lean line 1060). Same hypotheses and conclusion up to notation. The label is correct.

Verdict: PASS

Reasons: same hypotheses and conclusion as Theorem 1.32 up to the standard identifications (Radon measure as locally finite Borel measure, real-valued representative), the average convention is stated and harmless, and the Fidelity section lists the three differences correctly; the Mathlib claim is accurate.
