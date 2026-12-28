# Claude audit of Cylinder-Sobolev-Test-Density

## Premises (source first)
Evans PDE 5.3.3 Thm 3 (approximation by functions smooth up to the boundary, 1 <= p < infinity), here in its first-order periodic-cylinder form: the cylinder is (0,T) x T^d with measure L^1|(0,T) x Haar (mass 1), W^{1,p} is the space of u in L^p with weak time derivative (tests vanishing at the time faces) and weak spatial derivatives (periodic tests, no face condition) in L^p. Then u is the W^{1,p}-limit of periodic C^1 functions on the closed cylinder: one sequence phi_k with phi_k -> u, d_t phi_k -> g_t, d_i phi_k -> g_i in L^p. Standing: p finite, 1 <= p; T of any sign (T <= 0 gives the zero measure).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N | source |  |
| T : R | standing | horizon; T <= 0 allowed, zero measure, trivially true |
| p : ENNReal, Fact (1 <= p) | source |  |
| hp : p != top | source | Evans 1 <= p < infinity; density fails in W^{1,infinity} |
| u : SobolevGraph d T p | source | the Sobolev space; definition body checked below |
| phi : N -> C1PeriodicTest d (C^1 on R x R^d, spatially periodic) | source | smooth up to the time faces, no vanishing imposed |

## Definitions the statement depends on (read after the premises)
cylinderMeasure = volume|(0,T) x torusMeasure: matches. weakGraph = kernel of functionals pairing the coordinate classes with periodic C^1 tests: the time-derivative coordinate is tested only with tests vanishing at both faces, spatial coordinates with all periodic tests, and the value coordinate pairs with the derivative of the test: <g_i,phi> + <f, d_i phi> = 0. That is the weak-derivative definition of W^{1,p}. valueMap/timeDerivativeMap/spaceDerivativeMap are the coordinate projections. phi.toCylinder, timeDeriv, spaceDeriv evaluate on the cell section; derivatives are fderiv of a ContDiff 1 function so genuine. No junk.

## Source against note / Lean
Conclusion: exists phi with the three eLpNorm limits (time derivative and each spatial derivative, simultaneously, with one sequence). eLpNorm of the difference of the descended test and a chosen representative (Lp coe) is a genuine norm. True by convolution in time (after the inward affine time change) and on the torus; own check agrees with the note's sketch. Not weakened: the three limits are the full W^{1,p} convergence.

## Vacuity / junk
T <= 0 is a genuine degenerate case (all norms zero). For T > 0 the tests are bounded (toCylinder_memLp_top), so the norms are finite quantities.

## Mechanical warnings
None noted.

Verdict: PASS
