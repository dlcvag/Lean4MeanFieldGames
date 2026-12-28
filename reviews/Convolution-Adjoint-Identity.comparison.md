# Fidelity comparison: Convolution-Adjoint-Identity

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Lean

Source read: Brezis (2011), Proposition 4.16, printed p. 105 (PDF p. 120, page image inspected), with Theorem 4.15 (Young) on printed p. 104 (PDF p. 119) which fixes the setting: f in L^1(R^N), g in L^p(R^N), 1 <= p <= infinity, and (f * g)(x) = integral of f(x-y) g(y) dy, defined for a.e. x. Notation: f-check(x) = f(-x). Chapter standing assumption: measure space, here Lebesgue measure on R^N, real-valued measurable functions.

Proposition 4.16: f in L^1, g in L^p, h in L^{p'} (p' the conjugate exponent). Then the integral over R^N of (f * g) h equals the integral of g (f-check * h). The proof shows F(x,y) = f(x-y) g(y) h(x) is in L^1(R^N x R^N) by Young and Holder and applies Fubini; implicitly both integrands are integrable.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : N | ruled | plan.md section 14 (explicit Euclidean setting). The book has N >= 1; d = 0 gives a one-point space with Dirac volume, where convolution is the product f(0) g(0) and the identity is trivially true. For d >= 1 it is the book. |
| p q : ENNReal with [ENNReal.HolderConjugate p q] | source | 1 <= p <= infinity and q = p' (Theorem 4.15's range and the conjugate exponent), endpoints (1, infinity) and (infinity, 1) included, as in the book. |
| f g h : EuclideanSpace R (Fin d) -> R | typing | R^d with the Euclidean norm, real values; representatives of classes. |
| hf : Integrable f volume | source | f in L^1. |
| hg : MemLp g p volume | source | g in L^p. |
| hh : MemLp h q volume | source | h in L^{p'}. |
| Conclusion: Integrable ((f * g) h) | source | Used in the book's proof (F in L^1), needed for the left integral to mean anything. True and stronger than the printed text. |
| Conclusion: Integrable (g (f-check * h)) | source | Same. |
| Conclusion: integral of (f * g) h = integral of g (f-check * h) | source | The printed identity. |

## Constants and witnesses

No constants or witnesses; the conclusion is an identity of two real numbers, with no dependence to hide.

## Traps

- Junk integrals: both outer integrals are preceded by concluded integrability, so neither can be the junk 0. The inner convolutions are Mathlib's `convolution` (a Bochner integral at each x), which is the junk 0 only at the null set of x where y -> f(x-y) g(y) is not integrable (Theorem 4.15 says this is a null set). Changing an integrand on a null set does not change the outer integral or integrability, so this matches the book's a.e. definition. The identity is not vacuous: take f = g = h = indicator of the unit ball, d = 1, p = q = 2: both sides are positive.
- Convolution convention: Mathlib's (f * g)(x) = integral of f(t) g(x-t) dt equals the book's integral of f(x-y) g(y) dy by the substitution y = x - t. For the second, Mathlib's (f-check * h)(x) = integral of f(-t) h(x-t) dt = integral of f(s-x) h(s) ds, which is the book's (f-check * h)(x) = integral of f-check(x-z) h(z) dz = integral of f(z-x) h(z) dz. Same.
- Measurability: `MemLp` includes a.e. strong measurability, the book's measurability. Real-valued, as in the book.
- Restriction: none; both endpoints and all conjugate pairs are covered.
- Extra hypotheses: none.
- Mathlib restatement: no; the Lean proof does the Fubini argument with Young's inequality (a project lemma) in about 100 lines, not one or two Mathlib lemmas.
- Standalone Statement: it defines f-check but never defines "f * g". The convolution of an L^1 and an L^p function is standard notation (Brezis Theorem 4.15); I record this as a minor finding, not a failure, since the symbol is universally understood. Mathematics is in LaTeX.
- Fidelity section: accurate (Proposition 4.16, p. 105).

Verdict: PASS

All printed hypotheses and the printed identity are present; the only additions are the integrability conclusions that the book's proof establishes, and d = 0, which is trivially true.
