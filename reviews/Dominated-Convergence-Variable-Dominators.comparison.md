# Fidelity comparison: Dominated-Convergence-Variable-Dominators

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Lean

Source read: Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition, Chapter 1, Theorem 1.19 (Dominated Convergence) and Theorem 1.20 ("Variant of Dominated Convergence Theorem"), printed p. 28 (PDF p. 44; offset 16 confirmed in Chapter 1: the page header reads 28 on PDF page 44).

Premises of Theorem 1.20: a measure mu in the book's sense (an outer measure on a set X); g and g_k are mu-summable; f and f_k are mu-measurable (functions into [-infinity, infinity]). Assume f_k -> f mu-a.e., |f_k| <= g_k (for every k, the book prints it without "a.e." because functions are identified up to null sets), g_k -> g mu-a.e., and the integrals of g_k converge to the integral of g. Conclusion: the integral of |f_k - f| tends to 0. The book's proof is "similar to the Dominated Convergence Theorem" and is not written out.

## Note Statement versus source

The note's Statement is on an arbitrary measure space (alpha, mu), real-valued f_k, f_0, g_k, g_0, f_k a.e. strongly measurable, g_k and g_0 integrable, and the four hypotheses 1-4 as in the book. It matches the book hypothesis by hypothesis. It is self-contained (no undefined symbol).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| alpha, [MeasurableSpace alpha], mu : Measure alpha | ruled | The book uses an outer measure on a set X; its mu-measurable sets form a complete sigma-algebra, so the book is the case "alpha = X with that sigma-algebra". plan.md section 14, "Measure theory: general measures, with the hypotheses actually needed". |
| f g : N -> alpha -> R, f0 g0 : alpha -> R | typing | The book allows [-inf, inf]-valued functions. Here the hypotheses force finiteness off a null set: g is integrable hence finite a.e., |f_k| <= g_k a.e., and f is the a.e. limit; modifying on a null set changes none of the hypotheses or the conclusion. So the real-valued statement is equivalent to the extended-valued one. (Flagged in the report as a judgment: this is the only place where "real-valued where the book has extended-valued" arises, and here it is a null-set matter.) |
| hf : each f k AEStronglyMeasurable mu | source | Book: f_k mu-measurable. A.e. strongly measurable is weaker, hence more general, and in R coincides with a.e. measurability. |
| hg : each g k Integrable mu | source | Book: g_k mu-summable. |
| hg0 : Integrable g0 mu | source | Book: g mu-summable. |
| hf_lim : f_k -> f0 a.e. | source | Book hypothesis. |
| hdom : forall k, abs (f k) <= g k a.e. | source | Book hypothesis (for each k). |
| hg_lim : g_k -> g0 a.e. | source | Book hypothesis. |
| hg_int : integral g_k -> integral g0 | source | Book hypothesis. |
| f0 measurability (not a hypothesis) | source | The book assumes f mu-measurable; the Lean derives AEStronglyMeasurable f0 from the a.e. limit (`aestronglyMeasurable_of_tendsto_ae`). This is weaker as a hypothesis, so the Lean statement is at least as strong. |

## Constants and witnesses

None: the conclusion is a limit statement, no witnesses.

## Traps

- Junk values: the Bochner integral is 0 for non-integrable integrands. Integrability of each |f_k - f_0| is not a hypothesis but is proved inside the proof (`Integrable (f k)` from `mono'`, and `f0` integrable by domination by g0), so the conclusion is not an artifact of the 0 convention. The hypothesis hg_int uses integrals of integrable functions. No other junk.
- Vacuity: hypotheses are satisfiable (f_k = g_k = g_0 = 1 on a probability space).
- Measurability: it is a hypothesis for f_k (as in the source) and a derived fact for f_0. Integrability is a hypothesis for g_k, g_0 and derived for f_k, f_0.
- Truth as mathematics: true (Pratt / generalized dominated convergence). Own sketch: |f_0| <= g_0 a.e. by passing to the limit in |f_k| <= g_k. Put G_k = g_k + g_0 - |g_k - g_0|; then 0 <= G_k <= 2 g_0 a.e. and G_k -> 2 g_0 a.e., so by ordinary dominated convergence the integral of G_k tends to 2 integral g_0, which with hg_int gives integral |g_k - g_0| -> 0. Put H_k = max(|f_k - f_0| - |g_k - g_0|, 0); then 0 <= H_k <= 2 g_0 a.e. and H_k -> 0 a.e. (because |f_k - f_0| -> 0), so integral H_k -> 0, and |f_k - f_0| <= H_k + |g_k - g_0|. Done.
- Not a Mathlib restatement: Mathlib has only the fixed-dominator theorem `MeasureTheory.tendsto_integral_of_dominated_convergence`; the proof here is a genuine derivation from it (about 80 lines).
- Fidelity section: accurate. The challenge module is named Lusin and also holds this theorem; harmless.

Verdict: PASS

Reasons: every hypothesis and the conclusion agree with Theorem 1.20; the generalization to abstract measure spaces and a.e. strong measurability is permitted by plan.md section 14 and I sketched the truth; the only departure (real-valued instead of extended-valued functions) is a null-set modification forced by the hypotheses.
