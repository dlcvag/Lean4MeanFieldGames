# Claude audit of Euclidean-Spatial-Gradient

## Premises (source first)
Gomes-Pimentel-Voskanyan (2016) Sec 1.1.1 p.9, Sec 3.1 p.19: for u : R^d -> R differentiable, the spatial gradient Du(x) in R^d has i-th coordinate d_i u(x) = Du(x) e_i, used as the momentum argument of the Hamiltonian H(x, Du(x)).

## Binder table (definition)
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N | source |  |
| u : EuclideanSpace R (Fin d) -> R | source |  |
| x : EuclideanSpace R (Fin d) | source |  |

## Definition verdicts
- Body: spatialGrad u x = toLp 2 (i |-> partialDeriv i u x), with partialDeriv i u x = fderiv R u x (single i 1), the approved coordinate derivative (note Smooth-Periodic-Function). For u differentiable at x this is the Euclidean gradient: the representing vector of the Frechet derivative in the standard orthonormal basis.
- Carrier/type: EuclideanSpace R (Fin d) via WithLp.toLp 2, so the vector carries its Euclidean norm as in the source.
- Representatives: none; pointwise definition of the classical gradient, as in the source.
- Characterizes the source's notion: yes wherever u is differentiable at x (the source's setting: classical solutions). Where u is not differentiable at x, Mathlib's fderiv is 0 so the definition returns 0: this is a junk value, disclosed in the note and in the Spec docstring of partialDeriv ("applications require differentiability"); every theorem using spatialGrad assumes ContDiff (or C^1 of the composed drift), so the junk branch is never relied on. This is the same convention as the approved coordinate derivative, not a new choice.
- Arbitrary choice: no Classical.choose; only the fderiv junk 0, as above.

## Mechanical warnings
None.

Verdict: PASS
