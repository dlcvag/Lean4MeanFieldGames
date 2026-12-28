# Fidelity audit (claude): Scalar-Conservation-Law-Integral-Solution

## Premises from the source
Evans 2010, section 3.4.1, Definition and equations (2) and (4) (p. 136; repeated in section 3.4.3 (37)(i)). For u_t + F(u)_x = 0 in R x (0,infinity), u = g at t = 0: a test function is v : R x [0,infinity) -> R smooth with compact support; u in L^infinity(R x (0,infinity)) is an integral solution if the double integral over t > 0 of (u v_t + F(u) v_x) plus the integral over R of g v(x,0) dx is 0 for every test function v. (Evans' F is smooth and g is a bounded function; the integrals are meaningful because u is bounded.)

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| F : R -> R, g : R -> R | source | flux and initial datum (no regularity needed to state the notion; integrability clauses control junk) |
| u : R -> R -> R with (x,t) -> u x t in L^infinity on t > 0 | source | u in L^infinity(R x (0,infinity)) |
| test function v : C^1 on the closed half-plane t >= 0 with compactly supported closure of {v not 0} | source | the book's test functions are smooth compactly supported on R x [0,infinity); the C^1 class is the same class up to density: every smooth compactly supported function is C^1, and every C^1 compactly supported function on the half-plane is a limit of smooth ones in C^1 with supports in a fixed compact set, so for u, F(u) locally integrable the identities for the two classes are equivalent |
| IntegrableOn of u v_t + F(u) v_x on t > 0 and Integrable of g v(.,0), as part of the definition | typing | needed so that the Bochner integrals in the identity are genuine and not the junk value 0; for the book's setting (F continuous, u and g bounded) they hold automatically since v has compact support |
| identity: integral over t > 0 plus integral over R equals 0 | source | equation (4) |

## Note against Lean
Lean: IsIntegralSolution F g u := MemLp (uncurry u) top (volume.restrict {0 < t}) and for all v with ContDiffOn 1 on {0 <= t} and compact closure of the support in the half-plane: IntegrableOn (u v_t + F(u) v_x) on {0 < t}, Integrable (g . v(.,0)), and the sum of integrals is 0. The partial derivatives are deriv of the slice functions at points with t > 0 (interior of the half-plane, so classical) and are genuine. At t = 0, v(x,0) is just the value. Matches the note and equation (4). The initial condition is encoded weakly through the g term, as in the source (the book never says u(.,0) = g pointwise for integral solutions).

## Definition verdicts
Body: correct. Type: Prop. Representatives: depends on u only through its a.e. class (integrals and L^infinity) and on g a.e., as in the source. Characterizes the source concept: yes. No arbitrary choice or junk value: integrability is required explicitly. n/a to division. The note's remark about equivalence "when u in L^infinity and F continuous on the essential range" is accurate and in fact only local integrability of F(u) is needed.

Verdict: PASS
