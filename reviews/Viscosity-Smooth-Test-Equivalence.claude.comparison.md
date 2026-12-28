# Fidelity audit (claude, claude-audit-1): Viscosity-Smooth-Test-Equivalence

Rechecked on 4 December 2026 against the branch spec/viscosity-relative-extrema. The three theorem statements and the note's statement are textually unchanged since abfe8f56, but the definitions they unfold to changed: `IsViscositySubsolution` and `IsViscositySupersolution` (lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean) now test at extrema relative to `I ×ˢ univ` (`IsLocalMaxOn`/`IsLocalMinOn`) instead of ambient `IsLocalMax`/`IsLocalMin` (owner's ruling of 3 December 2026, docs/SPEC_CHANGES.md). The row on the extremum condition and the definition check below are revised accordingly; every other row and verdict still holds. Source re-read: Evans, literature/books/foundations/Evans2010.pdf, printed pp. 582-583 (definition, (16)-(17)) and p. 586 (Section 10.2).

## Premises (from the source, before the Lean)

Evans, PDE, 2nd ed., Section 10.1.1 (conditions (16)-(17), printed pp. 582-583) and the proof of Theorem 1 in Section 10.1.2, Step 2 (printed pp. 585-586). Evans considers u_t + H(Du, x) = 0 in R^n x (0,infinity), u bounded and uniformly continuous. Definition: u is a viscosity solution if (i) u = g at t = 0, and for each test function v in C^infinity(R^n x (0,infinity)): (16) if u - v has a local maximum at (x0,t0) in R^n x (0,infinity), then v_t(x0,t0) + H(Dv(x0,t0), x0) is at most 0; (17) if u - v has a local minimum there, the expression is at least 0. In Step 2 of the proof of Theorem 1 he shows that the same conditions hold with C^1 test functions (mollify the C^1 function, use the strict local maximum obtained by adding a small quadratic term, extract maximizers converging to the original point, pass to the limit using continuity of H and of Dv). Section 10.2 (p. 586) uses the same notion on (0,T).

## Source against note

The note states, as a standalone equivalence, the passage between C^infinity(I x R^d) test functions on an open time interval I (covering (0,infinity) and (0,T)), with the Hamiltonian allowed to depend on (t, x, p) and be merely continuous on I x R^d x (R^d)*, and testing against globally C^1 functions on R x R^d. This is the content of Step 2 (and its analogue for supersolutions), generalized from the autonomous H(Du,x) on (0,infinity) to a continuous H(t,x,p) on an open I (plan.md section 14: a general parameter setting; the same argument applies verbatim since only continuity of H and of Dphi is used). Direction smooth-to-C^1 (the subsolution case): given a global C^1 phi with a local maximum of u - phi at (t0,x0) in I x R^d, replace phi by phi + |p - p0|^2 for a strict maximum, mollify (phi_eps tends to phi in C^1_loc), take maximizers p_eps of u - phi_eps on a small closed ball (they exist by continuity of u and tend to p0 by strictness), apply the smooth inequality at p_eps, and pass to the limit using continuity of H and of D phi. Direction C^1-to-smooth: for phi in C^infinity(I x R^d) with a local maximum at (t0,x0), multiply by a smooth compactly supported cutoff equal to 1 near (t0,x0) to get a globally C^infinity (hence C^1) function agreeing with phi near the point, so the local maximum and the derivative are unchanged. Both directions are correct and the statement is true as written.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| d natural number | source | Dimension |
| I open subset of R | ruled | Source has (0,infinity) or (0,T), both open intervals; arbitrary open I is a harmless generalization of a domain; section 14, proof above |
| H continuous on I x R^d x (R^d)* (with the spatial derivative as a continuous linear functional, isometric to R^d) | ruled | Source has the autonomous H(p, x) continuous; time dependence added; section 14, proof above (only continuity of H is used) |
| u continuous on I x R^d | source | u continuous (bounded uniformly continuous in Theorem 1; only continuity is used) |
| test functions phi in C^infinity(I x R^d) versus globally C^1 on R x R^d | source | (16)-(17) with C^infinity test functions and the C^1 test functions of Step 2 |
| local maximum (resp. minimum) of u - phi relative to I x R^d at (t0,x0) in I x R^d (on both sides of the iff: the right side explicitly, the left side through the definition, which now also uses IsLocalMaxOn/IsLocalMinOn on I x R^d) | source | The condition of (16), (17); since hI makes I x R^d open, a local extremum relative to it is exactly Evans's ambient local extremum at an interior point, so neither side uses the disclosed non-open extension of the definition |
| the inequality D phi(t0,x0)(1,0) + H(t0,x0, D_x phi(t0,x0)) at most (resp. at least) 0 | source | (16) and (17), with D_x phi represented as the Frechet derivative composed with the inclusion of the spatial variable |

## Definition and junk checks

IsViscositySubsolution, IsViscositySupersolution and IsViscositySolution are predicates with arguments whose test functions are globally C^1 (so the Frechet derivative is genuine everywhere) and whose extremum condition is now the local extremum relative to I x R^d at a point of I x R^d. Under hI this coincides with the ambient local extremum, so the change of definition doesn't change the truth or meaning of the equivalence: the C^1-to-smooth direction still uses a cutoff (a global C^1 function agreeing with phi near the point has the same relative extremum and derivative), and the smooth-to-C^1 direction still uses the strict-maximum and mollification argument, with maximizers taken in a small closed ball inside I x R^d. For phi in C^infinity(I x R^d), the derivative at points of the open set I x R^d is a genuine Frechet derivative. No integrals, no division, no argument-free Prop. Constants: none. Vacuity: I = (0,1), H = 0, u = 0. Claim 3 (solution) is the conjunction of 1 and 2.

`mfg.py coherence` prints no warning for this note or its declarations.

Verdict: PASS
