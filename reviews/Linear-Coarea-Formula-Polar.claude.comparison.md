# Fidelity audit (claude, claude-audit-2): Linear-Coarea-Formula-Polar

## Premises (from the source, before the Lean)

Evans and Gariepy 2015, Section 3.4.1, Lemma 3.4 (printed p. 126, text read): L : R^n to R^m linear, A in R^n Lebesgue measurable; then (i) y to H^{n-m}(A cap L^{-1}{y}) is L^m-measurable and (ii) the integral over R^m of H^{n-m}(A cap L^{-1}{y}) dy equals [[L]] L^n(A). Case 3 of the proof writes L = S o O* with S : R^m to R^m symmetric, O : R^m to R^n orthogonal (Ox . Oy = x . y, i.e. O* o O = I_m, Section 3.2 p. 108-109) and [[L]] = abs(det S). The book's H^s is normalized so that H^n = L^n on R^n (Theorem 2.5). The case dim L(R^n) less than m gives [[L]] = 0 with both sides 0. Quantifiers: any L, any polar factorization, any measurable A; no constants.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| E, F finite-dimensional real inner product spaces with Borel sigma-algebras and volume | typing | Source uses R^n and R^m; an isometry to Euclidean space carries volume, H^d, adjoints, symmetry and determinants, so the statement is the same; the challenge also carries the EuclideanSpace versions |
| L : E to F linear | source | The linear map L |
| O : F to E linear, S : F to F linear | source | The factors of the polar decomposition L = S o O* |
| hO : adjoint O o O = id | source | O is orthogonal in the book's sense (Ox . Oy = x . y) |
| hS : S symmetric | source | S symmetric in the polar decomposition (unused in the proof, harmless) |
| hL : L = S o adjoint O | source | The factorization L = S o O* |
| A with NullMeasurableSet A volume | source | A is L^n-measurable (Lebesgue measurability is null-measurability of the completion) |

## Theorem verdicts

- Conclusion: lintegral of mu_HE[dim E minus dim F] of the fiber equals ofReal abs(det S) times volume A in the extended nonnegative reals. This is Lemma 3.4(ii) with [[L]] = abs(det S), written for an arbitrary polar factorization; for any such factorization abs(det S)^2 = det(L L*), so [[L]] is the same number.
- Normalization: mu_HE is Mathlib's Euclidean Hausdorff measure, scaled so it equals volume on EuclideanSpace; since the book's H^d is also a Haar-multiple of the Hausdorff measure agreeing with L^d on R^d, the two coincide.
- Natural subtraction: O* o O = id forces O injective, so dim F is at most dim E and no truncation occurs. The m = 0 case is consistent (det of a map on the zero space is 1, volume on F is a Dirac mass of 1, the fiber is all of A and its H^n measure is volume A).
- Constants and witnesses: none.

## Vacuity and junk values

Hypotheses are satisfiable whenever dim F is at most dim E (polar decomposition, Theorem 3.5). The integral is the extended lintegral so there is no integrability junk; non-measurability of the integrand is handled because the integrand is a.e. measurable by part (i) (companion statement), and for the lower integral the value agrees. 0 times infinity is 0 in the extended reals, matching the source in the degenerate case det S = 0 (where the fibers are a.e. empty). Only citation slip: the note's reference to a Definition 3.4(ii) on p. 111 is the Jacobian definition of Section 3.2, not a Lemma 3.4 item; the cited result (Lemma 3.4(ii) p. 126) is correct. The Lean statement agrees with the challenge signature.

## Weak target and coherence

This is exactly the source lemma part (ii) in polar form, not a stepping stone to something weaker. No argument-free Prop in the closure.

Verdict: PASS
