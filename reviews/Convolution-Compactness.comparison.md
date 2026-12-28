# Fidelity comparison: Convolution-Compactness

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Lean

Source read: Brezis (2011), Corollary 4.28, printed p. 114 (PDF p. 129, page image inspected), with Theorem 4.26 (Kolmogorov-M. Riesz-Frechet), printed pp. 111-113 (PDF pp. 126-128), and Theorem 4.15 (Young), p. 104.

Corollary 4.28: G in L^1(R^N) fixed, B a bounded set in L^p(R^N) with 1 <= p < infinity, F = G * B. Then F restricted to Omega has compact closure in L^p(Omega) for every measurable Omega of finite measure. Implicit: G * u lies in L^p (Young), so F is a subset of L^p; the proof checks boundedness and the translation estimate ||tau_h f - f||_p <= ||tau_h G - G||_1 ||u||_p and applies Theorem 4.26. Real-valued functions on R^N with Lebesgue measure.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : N | ruled | plan.md section 14 (explicit Euclidean setting); N >= 1 in the book, d = 0 is a point and the claim there is trivial (a bounded subset of a finite-dimensional space has compact closure). |
| p : ENNReal, [Fact (1 <= p)], hp_top : p != top | source | 1 <= p < infinity. |
| G : R^d -> R, hG : Integrable G volume | source | G in L^1(R^N). |
| iota : Type*, u : iota -> R^d -> R | typing | A bounded set B is the same as a family indexed by itself; a family's range is a set, so the family version is equivalent. Representatives of classes. |
| hu : forall i, MemLp (u i) p volume | source | Elements of B lie in L^p. |
| h_bdd : IsBounded (range (i => toLp (u i))) | source | B bounded in L^p(R^N), in the Lp norm. |
| Omega, hOmega_meas : MeasurableSet Omega | source | "any measurable set". |
| hOmega_fin : volume Omega < top | source | "with finite measure". |
| Conclusion: exists hconv : forall i, MemLp (G * u i) p volume | source | Young's theorem; the book needs F to be a subset of L^p; true and stronger than printed text. |
| Conclusion: IsCompact (closure (range (i => toLp (restricted (G * u i))))) | source | Closure of F|Omega in L^p(Omega) is compact. The closure is in the norm topology of `Lp R p (volume.restrict Omega)`, the book's L^p(Omega). |

## Constants and witnesses

The only existential is the proof `hconv` (a Prop), which carries no data; no constants. The conclusion depends on G, B, p and Omega exactly as in the book.

## Traps

- Junk: `convolution` at x is junk 0 only where y -> G(x-y) u_i(y) is not integrable, a null set by Young; the class in L^p is unaffected, and MemLp of the function is asserted. `eLpNorm`/`toLp` use `MemLp` proofs so no infinity junk. No `sSup`, `finrank` or truncated subtraction. Restriction to Omega is `MemLp.restrict` into `Lp R p (volume.restrict Omega)`; so the compactness is in L^p(Omega), not in L^p(R^d) (an error that would make the claim false, see Remark 12 of the book). I checked the challenge text: it uses `((hconv i).restrict Omega).toLp`.
- Vacuity: hypotheses are satisfiable (take u_i = a single L^p function, G = any L^1 function); the conclusion is non-trivial in infinite-dimensional L^p.
- Restriction: none; p = 1 is included as in the book, the exponent p = infinity excluded as in the book. The set B is replaced by an equivalent family.
- Extra hypotheses: none.
- Mathlib restatement: no; it uses the project's local Kolmogorov-Riesz theorem plus Young.
- Standalone Statement: the convolution G * u_i is not defined in the Statement (standard notation, Brezis Theorem 4.15); recorded as a minor finding. "Closure of the restricted family in L^p(Omega)" is clear. Mathematics in LaTeX.
- Fidelity section: accurate (Corollary 4.28, p. 114).

Verdict: PASS

Same hypotheses, same conclusion as Corollary 4.28 (with Young's membership made explicit), compactness taken in L^p(Omega) with the norm topology.
