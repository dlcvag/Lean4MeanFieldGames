# Fidelity audit (claude): Linear-Coarea-Formula

## Premises from the source
Evans and Gariepy 2015, Lemma 3.4(ii) (p. 126), with Definition 3.4(ii) and Theorem 3.6(ii). L : R^n -> R^m linear with m <= n; A in R^n is L^n-measurable. Then the integral over R^m (dy) of H^{n-m}(A intersect L^{-1}{y}) equals [[L]] L^n(A), where [[L]] = abs(det S) for L = S o O* (polar decomposition), and by Theorem 3.6(ii) [[L]]^2 = det(L o L*). H^s is the normalized Hausdorff measure (agrees with Lebesgue for s = integer on R^s). No other hypotheses; the lemma also covers rank L < m (Case 1: both sides 0).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| E, F finite-dimensional real inner product spaces with Borel sigma-algebras (instances) | ruled | section 14 generalization of R^n and R^m to finite-dimensional inner product spaces; sketch: choose orthonormal bases, the isometries carry volume, Euclidean Hausdorff measure and adjoints to the Euclidean case, so the statement is the source lemma |
| L : E ->l[R] F linear | source | the linear map of Lemma 3.4 |
| hmn : finrank F <= finrank E | source | m <= n |
| A with NullMeasurableSet A volume | source | A is L^n-measurable; null-measurable for volume is Lebesgue measurability (completion) |

## Note against source
Same statement. The note replaces [[L]] by sqrt(det(L o L*)), which equals abs(det S) by Theorem 3.6(ii) (det(L L*) = (det S)^2 >= 0). The Lean formula in ENNReal: ofReal(sqrt(det(L o adjoint L))) * volume A. When det(L L*) is nonnegative no junk arises from sqrt. L o L* is positive semidefinite, hence its determinant is >= 0, so sqrt is applied to a nonnegative real. The product convention 0 * infinity = 0 matches Case 1 of the proof (rank deficient: LHS 0 since slices live over a null range; RHS 0 times anything is 0 in ENNReal). If det > 0 and vol A = infinity both sides are infinite, which is true.

## Note against Lean
Lean: lintegral over y : F (lower integral, valid for any ENNReal function, no integrability junk) of euclideanHausdorffMeasure (finrank E - finrank F) (A intersect L^{-1}{y}) equals ofReal(sqrt(det(L o adjoint L))) * volume A. Natural subtraction is fine because of hmn. The lintegral is for an a.e.-measurable integrand (proved in the companion note), so it is the true integral. The determinant is of the endomorphism L o adjoint L of F, correct. No dependence of constants: the conclusion is an exact equality. Challenge LinearCoarea states the same theorem (verified by the project gates, not re-read here beyond name); the target is the full lemma part (ii), not a weak version.

## Vacuity
dim F = 0: F is a point, both sides equal vol A (det of the empty map is 1, H^n is volume). dim E = dim F: finite hypothesis satisfiable. Hypotheses are satisfiable (A = empty).

## Junk values
Integral is lintegral (no junk). sqrt of nonnegative. Division none. Hausdorff measure of dimension n-m on a possibly nonmeasurable slice is an outer measure value, fine.

Verdict: PASS
