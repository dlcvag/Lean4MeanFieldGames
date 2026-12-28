# Fidelity comparison: Hausdorff-Content-Zero

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Lean

Source read: Evans and Gariepy, revised edition, Section 2.1, Definition of H^s_delta and H^s (PDF p. 98 onward), Lemma 2.1, printed p. 85 (PDF p. 101; offset 16 confirmed in Chapter 2: header 85 on PDF 101). The book's normalization: H^s_delta(A) = inf { sum_j alpha(s) (diam C_j / 2)^s : A in union C_j, diam C_j <= delta }, H^s = lim_{delta -> 0} H^s_delta, with alpha(s) = pi^{s/2} / Gamma(s/2 + 1) (so alpha(0) = 1). The book's s is a real number >= 0 (the proof says "obvious for s = 0, so assume s > 0").

Lemma 2.1 premises: A subset of R^n, and H^s_delta(A) = 0 for some 0 < delta < infinity. Conclusion: H^s(A) = 0. Proof: for s > 0, covers with small sum force every diameter small, so H^s_{delta(eps)}(A) <= eps with delta(eps) -> 0.

## Note Statement versus source

Normalization used by the Statement: UNNORMALIZED, gauge (diam C)^s with no factor alpha(s)/2^s (this is Mathlib's `hausdorffMeasure`, built from `mkMetric (fun r => r ^ s)`; I opened `Measure/Hausdorff.lean` lines 535-551). Since alpha(s)/2^s is a finite positive constant for every s >= 0, the book's content is exactly that constant times the note's content, for the same covers and the same delta; hence "content = 0" and "measure = 0" are the same conditions in both normalizations. The truth of the lemma does not depend on the normalization, and no constant is asserted. At s = 0 the factor is 1 anyway.

Dimension parameter: a real s with hypothesis 0 <= s (as in the book). For s < 0 the statement would be false in Lean (0^s = infinity, infinity^s = 0), so hs is necessary and is the book's s >= 0.

The Statement defines the content explicitly (with g_s(empty) = 0 and g_s(C) = (diam C)^s otherwise) but does not give a formula for H^s (it says "the unnormalized s-dimensional Hausdorff Borel measure"). That is a standard named object, readable, but I record it as a finding: the Statement should add H^s(A) = sup_{r>0} of the r-content and the convention x^0 = 1 for all x in [0, infinity] (0^0 = 1, infinity^0 = 1). That convention is the book's own (H^0({a}) = 1 uses 0^0 = 1) and is needed for s = 0: with the opposite convention the statement would be false for A a point, delta = 0.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| X, [EMetricSpace X], [MeasurableSpace X], [BorelSpace X] | ruled | The book is R^n. plan.md section 14 allows general settings for measure theory; proof sketch of truth below. |
| s : R, hs : 0 <= s | source | Book: s >= 0. |
| A : Set X | source | Arbitrary subset, as in the book (the Lean evaluates the Borel-regular measure as an outer measure on A via `hausdorffMeasure_apply`). |
| delta : R>=0-infinity | ruled | plan.md section 14 (The setting): the book's hypothesis 0 < delta < infinity is dropped, since the proof does not use it; the Lean allows delta = 0 and delta = infinity (more general). Sketch below. |
| h : the delta-content (unnormalized, over countable covers t : N -> Set X with A in union, ediam (t n) <= delta, summand "sup over nonempty of ediam^s") equals 0 | source | Book hypothesis H^s_delta(A) = 0, up to the positive constant alpha(s)/2^s. The summand with empty sets contributing 0 matches the book (empty cover members have no diameter contribution; Mathlib uses the same). |

## Constants and witnesses

None asserted.

## Proof sketch for the generalization (delta in [0, infinity], extended metric spaces)

Let s > 0 and r > 0, eps > 0. Put rho = min(r, 1) and pick, from content 0, a cover (t_n) with diam <= delta and sum g_s(t_n) < min(eps, rho^s). Then every nonempty t_n has diam^s < rho^s, so diam t_n < rho <= r; hence (t_n) is admissible for the r-content and the r-content is below eps. So the r-content is 0 for every r > 0 and H^s(A) = sup_r (r-content) = 0. This uses nothing about delta (the delta bound is only used to make the cover admissible for the hypothesis) and nothing about X beyond the definition. For s = 0: if A is nonempty every cover has a nonempty member, contributing 1 (convention x^0 = 1), so the content is >= 1, the hypothesis is false and the statement vacuous; if A is empty the conclusion H^0(emptyset) = 0 holds. In an extended metric space diam may be infinity, and infinity^s = infinity for s > 0, which only helps. So the statement is true.

## Traps

- Junk values: ENNReal rpow with 0^0 = 1, infinity^0 = 1, 0^s = 0 for s > 0; used consistently with Mathlib's `hausdorffMeasure_apply`. `tsum` in ENNReal has no junk. Not a Bochner integral, no division.
- Truncated subtraction: none.
- Vacuity: hypothesis is satisfiable (e.g. A empty, or A countable with s > 0 and delta = 0, or A in a set of small s-content). At s = 0 it forces A empty, which is correct.
- Restriction of the class: none; Lean is more general in X and delta, same in A and s.
- Not a Mathlib restatement: the proof unfolds `hausdorffMeasure_apply` and does a quantitative argument (about 40 lines); no single Mathlib lemma.
- Fidelity section: accurate. Its item (3) correctly notes empty covers members give 0 even at s = 0.

Verdict: PASS

Reasons: the Lean is Lemma 2.1 in the unnormalized gauge (equivalent for vanishing statements because alpha(s)/2^s is a positive finite constant), generalized to extended metric spaces and delta in [0, infinity], which I proved true. The unstated x^0 = 1 convention and the missing formula for H^s are findings to add to the Statement, not mathematical errors.
