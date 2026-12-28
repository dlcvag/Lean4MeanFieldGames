# Fidelity audit (claude, claude-audit-2): Viscous-HJ-Classical-Uniqueness

## Premises (from the source, before the Lean)

Gomes, Pimentel and Voskanyan 2016, Chapter 3, Section 3.1, Proposition 3.1 (printed p. 19, text read): comparison for classical supersolution u and subsolution v of -u_t + H(x,Du) - Delta u (3.3)/(3.4) on T^d x [0,T) with u at least v at t = T gives u at least v on T^d x [0,T). Uniqueness of a classical solution of (3.1) -u_t + H(x,Du) = Delta u with given terminal data follows by applying it twice (the note says it is not a separately numbered theorem; the book does not print the corollary, which is immediate). The note's version is more general: a time-dependent H(x,t,p), viscosity epsilon at least 0, no regularity on H, and PDE and regularity assumed only for t in (0,T) with continuity on [0,T].

## Own verification

Let w = u - v. For tau in (0,T) consider [tau,T]: for delta greater than 0 put u_delta = u - delta t, so that u_delta solves the equation with right side strictly improved by delta. If w_delta = u_delta - v attains its minimum over R^d x [tau,T] (a compact quotient by periodicity) at (x_d, t_d) with t_d less than T then t_d is in [tau,T) where the equation and the spatial C^2 regularity hold and w_delta is differentiable in t, so D w_delta = 0 (the Hamiltonians cancel because H depends only on (x,t,p) evaluated at the same arguments), Delta w_delta is at least 0, and in time the derivative is 0 (t_d in (tau,T)) or at least 0 (t_d = tau, one-sided, equal to the two-sided derivative since tau is an interior time of (0,T)); subtracting the two equations gives -w_t + 0 - epsilon Delta w_delta = delta, while the left side is at most 0: contradiction. So the minimum is at T, where w_delta = u(T) - v(T) - delta T = -delta T; hence u - delta t - v is at least -delta T on [tau,T], and letting delta tend to 0, u at least v on [tau,T] for every tau in (0,T), then at t = 0 by continuity on [0,T]. Symmetrically v at least u. So u = v on R^d x [0,T]. True as stated, for every epsilon at least 0 and every function H.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| d natural number, T positive | source | T^d and the horizon [0,T] |
| epsilon real, 0 at most epsilon | ruled | epsilon at least 0 generalizes the coefficient 1 of Delta (and includes the first-order case); section 14, proof above |
| H : R^d to R to R^d to R arbitrary | ruled | Source has H(x,Du); time dependence is a harmless generalization (the proof only uses that H is a function of its arguments); section 14, proof above |
| u, v continuous on R^d x [0,T] and Z^d-periodic in x for each t in [0,T] | source | Functions on T^d x [0,T] |
| C^2 in x for t in (0,T); differentiable in t for t in (0,T) | source | Classical solutions; assumed only in the open time interval (a weaker requirement than the source's [0,T)), the proof above only needs them there |
| the equations -u_t + H(x,t,Du) = epsilon Delta u and the same for v, for t in (0,T) | source | (3.1) for classical solutions u, v |
| u(x,T) = v(x,T) | source | Equal terminal data |

## Verdicts and junk values

Conclusion u = v on R^d x [0,T]. Junk: deriv at t in (0,T) of a differentiable function and partial derivatives of C^2 functions: genuine; no integrals or division. Constants: none. Vacuity: u = v constant when H(x,t,0) = 0; or the periodic backward heat solution with H = 0. d = 0 gives ODE uniqueness. The statement is the immediate corollary of the comparison principle (the note says so; a stepping stone to nothing weaker: it is the uniqueness statement itself). Lean statement equals the challenge in Challenges.PDEBase.HamiltonJacobi.ClassicalComparison.

Verdict: PASS
