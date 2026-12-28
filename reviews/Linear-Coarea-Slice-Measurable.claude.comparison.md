# Fidelity audit (claude): Linear-Coarea-Slice-Measurable

## Premises from the source
Evans and Gariepy 2015, Lemma 3.4(i) (p. 126). L : R^n -> R^m linear, A in R^n an L^n-measurable set. Then y -> H^{n-m}(A intersect L^{-1}{y}) is L^m-measurable. The implicit standing assumption is m <= n (so n - m is a dimension). H^s is normalized Hausdorff measure.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| E, F finite-dimensional real inner product spaces with Borel structures | ruled | section 14 generalization of R^n and R^m; sketch: orthonormal bases give isometries preserving volume, Euclidean Hausdorff measure and the map structure, so the claim is the source lemma |
| L : E ->l[R] F | source | the linear map |
| hmn : finrank F <= finrank E | standing | m <= n, implicit in H^{n-m} of the source and explicit in Lemma 3.4 context (section 3.4.1 assumes m <= n) |
| NullMeasurableSet A volume | source | A is L^n-measurable |

## Note against source
Source: L^m-measurable function. Lean: AEMeasurable (fun y => mu_HE[finrank E - finrank F](A inter L^{-1}{y})) volume. For a function into [0, infinity], AEMeasurable with respect to volume means that it agrees a.e. with a Borel function, which is exactly measurability with respect to the Lebesgue-completed sigma-algebra. So the Lean conclusion is the source's conclusion, not weaker. The note openly says strict Borel measurability fails in the rank-deficient intermediate case, which is the reason for the formulation.

## Note against Lean
Statement in Lean matches the note exactly (same hypotheses, same target function, same measure). The function takes values in ENNReal, so no junk. The slice is A intersect L^{-1}{y} with set preimage, no choice. Natural subtraction harmless under hmn.

## Weak targets / vacuity
Not a weak target: it is the full Lemma 3.4(i). Hypotheses satisfiable (A empty, any L). Dimensions 0 allowed.

## Constants
None, qualitative statement.

Verdict: PASS
