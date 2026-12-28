# Fidelity audit (claude, claude-audit-2): Wave-Uniqueness-Interval

## Premises (from the source, before the Lean)

Evans, PDE, 2nd ed., Section 2.4.3a, Theorem 5 (printed p. 82, page read as an image; PDF page 98). U in R^n bounded open with smooth boundary, U_T = U x (0,T], Gamma_T = closure of U_T minus U_T (the lateral boundary and the bottom), T greater than 0. Problem (45): u_tt - Delta u = f in U_T, u = g on Gamma_T, u_t = h on U x {t = 0}. Theorem 5 (Uniqueness for the wave equation): there exists at most one function u in C^2(closure of U_T) solving (45). The proof is the energy method: for the difference w of two solutions, e(t) = (1/2) times the integral of (w_t^2 + |Dw|^2) is differentiable with e'(t) = integral of w_t (w_tt - Delta w) = 0 (the boundary term vanishes because w_t = 0 on the lateral boundary), e(0) = 0, so w_t = Dw = 0 and w = 0.

## Source against note

The note proves the n = 1 case, U = (a,b), a bounded interval (the title and the Statement say so, and the Fidelity section states that Evans works on a bounded smooth domain in R^n and that the Lean specializes to an interval); it is a restricted case of Theorem 5 and counts as a stepping stone, not as the source theorem (the book's Theorem 5 stays open for n greater than 1). Two solutions of the same problem are encoded directly: u and v in C^2 of the closed rectangle with the same wave operator on (a,b) x (0,T] (a common arbitrary forcing f), equal Dirichlet values on x = a, x = b for t in [0,T], equal initial displacements on [a,b], equal initial velocities on (a,b). This is exactly the statement "the difference of two solutions of (45) with the same f, g, h vanishes", which is Theorem 5 in the interval case.

## Own verification of the statement

w = u - v is C^2 on the closed rectangle Q, with w_tt = w_xx on (a,b) x (0,T], w = 0 on x = a, b for all t (so w_t = 0 there), w(.,0) = 0 (so w_x(.,0) = 0), w_t(.,0) = 0 on (a,b) and, by continuity, on [a,b]. The energy e(t) = (1/2) integral over (a,b) of (w_t^2 + w_x^2) is continuous on [0,T], differentiable on (0,T] (derivatives of C^2 functions on the compact Q are continuous, so differentiation under the integral is allowed), and e'(t) = integral of (w_t w_tt + w_x w_xt) = integral of w_t (w_tt - w_xx) + [w_x w_t] evaluated at a and b = 0. With e(0) = 0 we get e = 0, hence w_t = w_x = 0 on Q by continuity, hence w = w(.,0) = 0. True as stated.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| a, b real with a less than b; T positive | ruled | Source has a general bounded smooth domain U in R^n; here the interval (a,b), n = 1 (a restricted case): plan.md section 7, Restricted statements paragraph (decided 22 November 2026); T greater than 0 is source |
| u, v : R x R to R of class C^2 on the closed rectangle Q = [a,b] x [0,T] (ContDiffOn 2) | source | u in C^2(closure of U_T) (the rectangle is the closure of the cylinder); derivatives are taken within Q (waveDx, waveDt = fderivWithin), a rectangle has unique differentiability so these are genuine |
| equal wave operators u_tt - u_xx on (a,b) x (0,T] | source | The common forcing f of (45) (u_tt - Delta u = f in U_T); the equation need only hold with the same right side, f arbitrary |
| equal values on the lateral boundary for t in [0,T] | source | u = g on the lateral boundary of Gamma_T |
| equal initial displacements on [a,b] | source | u = g on the bottom of Gamma_T |
| equal initial velocities on (a,b) (derivative within Q) | source | u_t = h on U x {t = 0} |
| conclusion: u = v on Q | source | At most one solution |

## Verdicts and junk values

waveDx and waveDt are fderivWithin of C^2 functions on a set with unique differentiability, applied to the unit vectors; no junk. No integrals or division in the statement. Constants: none. Vacuity: u = v = 0, a = 0, b = 1, T = 1. Not a weak target within its scope: it is the full interval case of Theorem 5.

Verdict: PASS
