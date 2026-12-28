# Audit of Torus-Sobolev-Translation-Estimate-Top (claude)

## Premises from the source (Brezis 2011, Prop. 9.3, printed p. 267, as used in Thm 9.16 p. 286)
For u in W^{1,p}(Omega), 1 < p <= infinity, and h with |h| < dist(omega, boundary): ||tau_h u - u||_{L^p(omega)} <= |h| ||grad u||_{L^p(Omega)} (whole space: every h). Here the domain is the torus T^d with normalized Haar measure (periodic adaptation), real-valued, p = infinity only, and tau_h is translation by the quotient of an arbitrary Euclidean h.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| d : N (including 0) | typing | dimension |
| u : W1p d top | ruled | plan.md sec. 7, ruling of 22 Nov 2026 (periodic endpoint case): element of the approved Torus-Sobolev-Space at p = infinity; named "Top" in the declaration and Statement (decided by the owner, plan.md section 7 / section 14) |
| h : EuclideanSpace R (Fin d) | source | displacement, any h (no boundary restriction on the torus) |

## Note against source
Conclusion: ||tau_h value - value||_{L^infty} <= d ||h||_2 * sum_i ||d_i u||_{L^infty}. The source's constant is |h| times the L^p norm of the Euclidean gradient |grad u|. Since |grad u| <= sum_i |d_i u|, the source estimate is stronger than this one up to the dimensional factor d: the Lean statement is a weaker constant, which the note discloses explicitly ("coarser than the usual gradient bound; retained exactly as formalized"). The estimate is still a Lipschitz-type translation bound with the correct dependence on h, and it is true: the Lipschitz representative has constant at most the sum of the coordinate bounds (even without the factor d), by the note's mollification and Arzela-Ascoli argument. It does not count as an exact statement of Prop. 9.3 (p = infinity, torus). The weaker constant is harmless for its stated use (compactness).
d = 0: both sides 0 (translation is the identity).

## Vacuity / junk values
Satisfiable (u = 0 or a Lipschitz function). The norm is the L^infty-norm on Lp classes, translation is Mathlib's measure-preserving composition on classes (representative-independent). No integral/fderiv/division.

## Mechanical warnings
None.

Verdict: PASS
