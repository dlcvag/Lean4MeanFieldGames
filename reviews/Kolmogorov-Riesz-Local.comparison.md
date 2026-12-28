# Fidelity comparison: Kolmogorov-Riesz-Local

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Lean

Source read: Brezis (2011), Theorem 4.26 (Kolmogorov-M. Riesz-Frechet), printed pp. 111-113 (PDF pp. 126-128, page images inspected), with Remarks 11 and 12 (p. 113).

Theorem 4.26: F a bounded subset of L^p(R^N), 1 <= p < infinity, such that the translation modulus vanishes uniformly: for every eps > 0 there is delta > 0 with ||tau_h f - f||_p < eps for all f in F and all h with |h| < delta, where (tau_h f)(x) = f(x + h). Then the closure of F|Omega in L^p(Omega) is compact for every measurable Omega with finite measure (F|Omega is the set of restrictions of the elements of F to Omega). Remark 12 says one cannot conclude compactness of the closure of F in L^p(R^N) itself.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : N | ruled | plan.md section 14 (explicit Euclidean setting); N >= 1 in the book, d = 0 is a point and the claim there is trivial. |
| p : ENNReal, [Fact (1 <= p)], hp_top : p != top | source | 1 <= p < infinity. |
| iota : Type*, f : iota -> R^d -> R | typing | A set F in L^p as a family indexed by itself; the range of a family is a set, so the two are equivalent. Functions as representatives of classes. |
| hf : forall i, MemLp (f i) p volume | source | F is a subset of L^p(R^N). |
| h_bdd : IsBounded (range (i => toLp (f i))) | source | F bounded in L^p(R^N), in the Lp norm. |
| h_trans : forall eps > 0, exists delta > 0, forall h, ‖h‖ < delta -> forall i, eLpNorm (x => f i (x + h) - f i x) p volume < ofReal eps | source | The uniform translation condition (22) with the same order of quantifiers: delta is chosen after eps and before h and i, so it is uniform in i and h. The strict inequality and the L^p norm match. |
| Omega, hOmega_meas : MeasurableSet Omega | source | "any measurable set". |
| hOmega_fin : volume Omega < top | source | "with finite measure". |
| Conclusion: IsCompact (closure (range (i => toLp (restriction of f i to Omega)))) | source | The closure of F|Omega in L^p(Omega) is compact. The challenge text: `((hf i).restrict Omega).toLp (f i)` in `Lp R p (volume.restrict Omega)`, the book's L^p(Omega), closure in its norm topology. |

## Constants and witnesses

No constants or witnesses in the conclusion; the existential delta in the hypothesis depends on eps only, as in the book.

## Traps

- Junk: `eLpNorm (x => f i (x+h) - f i x) p volume` is infinity when the function is not a.e. strongly measurable; here f i is `MemLp`, and translation preserves volume, so the translate is a.e. strongly measurable and the quantity is the genuine L^p seminorm of the difference (it is finite). It is representative-independent because translation preserves null sets. A junk infinity could only make the hypothesis false, never spuriously true. No `sSup`, integral or division.
- Closure topology: norm topology of `Lp R p (volume.restrict Omega)`, which is the book's. Taking the closure in L^p(R^d) instead would contradict Remark 12; the challenge does restrict to Omega, as I read in the file.
- Vacuity: a single L^p function satisfies h_trans (continuity of translation in L^p, p < infinity), and a nonempty bounded equicontinuous family exists; the conclusion is a non-trivial compactness statement in an infinite-dimensional space. The empty family (iota empty) is allowed and trivially compact, harmless.
- Restriction: none. p = 1 is included (the book includes it); p = infinity is excluded (the book excludes it). Omega is any measurable set of finite measure, exactly as in the book.
- Extra hypotheses: none.
- Mathlib restatement: no; the proof (local cut-off, mollification, global Kolmogorov-Riesz) is a substantial project argument.
- Standalone Statement: complete; every symbol is defined ((f_i)|Omega, the translation condition). Mathematics in LaTeX.
- Error in the note's Fidelity section: it says the Lean "allows any measurable set Omega of finite Lebesgue measure (not only bounded open sets)" as if this were a generalization; Brezis already states "any measurable set with finite measure". The Lean is an exact match. No effect on the verdict.

Verdict: PASS

Hypotheses, quantifier order and conclusion (compactness of the closure of the restrictions in L^p(Omega)) agree with Theorem 4.26; the only change is a family in place of a set.
