# Claude audit of Lipschitz-Derivative-Zero-Set

## Premises (source first)
Evans-Gariepy Thm 3.3(i) (p.107): f : R^n -> R^m locally Lipschitz (Lipschitz on every compact set). Then Df = 0 L^n-a.e. on {f = 0}. By Rademacher f is differentiable a.e., and at density points of Z where f is differentiable the derivative vanishes.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| n m : N | source |  |
| f : EuclideanSpace R (Fin n) -> EuclideanSpace R (Fin m) | source |  |
| hf : LocallyLipschitz f | source | Mathlib's local Lipschitz equals Lipschitz on compacts in a proper space |

## Source against note / Lean
Conclusion: for volume.restrict {f = 0}-a.e. x, HasFDerivAt f 0 x. This asserts genuine Frechet differentiability with derivative zero (not fderiv = 0 junk), which is exactly "Df = 0 a.e. on {f=0}" and slightly more explicit about existence of the derivative. a.e. wrt the restriction to Z: same as a.e. x in Z. Z closed, hence measurable. Equivalence of local Lipschitz notions: in R^n, every point has a compact neighbourhood and compact sets are covered by finitely many such neighbourhoods, so both agree.

## Vacuity / junk
HasFDerivAt avoids the fderiv default. n = 0 or m = 0 trivial and consistent.

## Weak targets
Part (i) of Thm 3.3 fully; part (ii) excluded by the note, not claimed.

Verdict: PASS
