# Fidelity comparison: Spectral-Mapping-Spectrum

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: only the label `restates_mathlib: spectrum.map_polynomial_aeval` was added; the earlier PASS stands and the label checks out.

## Source premises (reconstructed before reading the Lean)

Brezis, Section 11.4, Proposition 11.32, equation (22), printed p. 367 (PDF 382, read; offset 15 confirmed); resolvent set and spectrum defined on p. 366 (rho(T) = lambda with T - lambda I bijective; sigma(T) its complement). E a Banach space over C, T in L(E), Q(t) a polynomial with complex coefficients (sum from k = 0, constants included). Assertion: Q(sigma(T)) = sigma(Q(T)). No degree condition and no nontriviality of E is stated (the book's proof factors Q(t) - mu over C).

## Binder table (spectrum_aeval_eq)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E with NormedAddCommGroup, NormedSpace C, CompleteSpace | source | Complex Banach space. |
| T : E ->L[C] E | source | T in L(E). |
| Q : C[X] | source | Any complex polynomial. |
| left side: set of mu with Q(T) - mu I not bijective (aeval T Q) | source | sigma(Q(T)), the book's definition of the spectrum by non-bijectivity. |
| right side: image under Q.eval of the set of t with T - t I not bijective | source | Q(sigma(T)). |

No constants. Junk values: none (no integral, norm quotient, fderiv, sSup or finrank). Edge cases: for E = {0} every operator is bijective and both sides are empty; for E nontrivial the spectrum is nonempty (Gelfand-Mazur, Brezis Proposition 11.30), so constant Q gives {c} on both sides. The note says this. Vacuity: E = C, T = identity.

## restates_mathlib check

The proof (SpectrumBasics.lean) rewrites both sets as `spectrum C` through `mem_spectrum_iff_not_bijective` (a bridge via `spectrum.mem_iff` and `ContinuousLinearMap.isUnit_iff_bijective`), then applies `spectrum.map_polynomial_aeval` (Mathlib/Analysis/Normed/Algebra/GelfandFormula.lean line 181: for a Banach algebra over C with a in A and p in C[X], spectrum (aeval a p) = image of eval over spectrum a) for nontrivial E, and an empty-set computation for E subsingleton. The statement is Mathlib's theorem for the Banach algebra of continuous linear maps, with the spectrum unfolded to non-bijectivity, plus the trivial case. The label is correct.

Verdict: PASS

Reasons: binder-by-binder match with equation (22), no restriction, edge cases handled correctly and disclosed; the Mathlib claim is accurate.
