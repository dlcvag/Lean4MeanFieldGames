# Fidelity audit (claude, claude-audit-2): Riemann-Problem-Rarefaction-Solution

## Premises (from the source, before the Lean)

Evans, PDE, 2nd ed., Section 3.4.4, Theorem 4 (ii) (printed pp. 153-155, pages read as images; PDF pages 169-171) and the definitions of Section 3.4.1-3.4.3. Standing assumptions of the section: F is uniformly convex and C^2 (p. 153: "We continue to assume F is uniformly convex and C^2", with G = (F')^{-1}); uniform convexity means F'' at least theta greater than 0. Riemann's problem: initial datum g(x) = u_l for x less than 0, u_r for x greater than 0, u_l not equal u_r. Integral solution (Section 3.4.1, (4)): u bounded and the integral over t greater than 0 of u v_t + F(u) v_x plus the integral of g v at t = 0 equals 0 for all test functions v on R x [0,infinity) with compact support. Entropy condition (Section 3.4.3 Lemma and Definition, p. 148): there is a constant C with u(x+z,t) - u(x,t) at most (C/t) z for all t greater than 0, x, z greater than 0. Theorem 4(ii): if u_l is less than u_r the unique entropy solution is u = u_l for x/t less than F'(u_l), G(x/t) for x/t between F'(u_l) and F'(u_r), u_r for x/t greater than F'(u_r) (formula (56)); the proof (p. 155) shows u is continuous on R x (0,infinity), an integral solution, and u(x+z,t) - u(x,t) at most Lip(G) z / t (Lip(G) = 1/theta), "so u also satisfies the entropy condition"; uniqueness is a consequence of Theorem 3.

## Source against note

The note states existence, continuity on the open half-plane, the entropy condition and the explicit Oleinik bound with C = 1/theta; it omits the uniqueness half of Theorem 4(ii), which depends on Theorem 3 (uniqueness of entropy solutions) not yet in the library. The omission is stated in the Fidelity section ("Uniqueness omitted"), and the Statement asserts nothing about uniqueness, so it is not presenting a restricted case as the whole theorem; I flag it as a stepping stone to the full Theorem 4(ii). Minor documentation slip: the Fidelity says Evans assumes F in C^infinity; at this point of the book (p. 153) the assumption is C^2 and uniformly convex (the smooth assumption is that of Theorem 1, Section 3.4.2); the Lean hypothesis is exactly C^2 with F'' at least theta, so the statement matches the source.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| F : R to R, ContDiff 2 | source | F is C^2 |
| theta positive, F'' at least theta everywhere | source | Uniform convexity of F |
| u_l, u_r with u_l less than u_r | source | The rarefaction case of Theorem 4(ii) |
| conclusion 1: IsIntegralSolution F (riemannInit) (riemannRarefaction) | source | u is an integral solution of the Riemann problem (Evans proof, step 2) |
| conclusion 2 and 4: entropy condition and the bound (1/theta)/t z | source | Evans: u(x+z,t) - u(x,t) at most Lip(G) z / t with Lip(G) = 1/theta (G is (1/theta)-Lipschitz because F'' at least theta) |
| conclusion 3: continuity on R x (0,infinity) | source | Evans: "the rarefaction wave u is continuous in R x (0,infinity)" |

## Definition checks (the statement's closure)

- IsIntegralSolution: u in L^infinity of the open half-plane; for every C^1 function v on the closed half-plane with compactly supported closure of the support, the integrand is integrable, g v(x,0) is integrable and the sum of the two integrals is 0. This is Evans' identity tested against C^1 instead of smooth functions, which is equivalent for bounded u (density), with integrability asserted explicitly so no integral junk. The derivatives used are partial derivatives of v at points with positive time (interior), genuine.
- riemannInit: u_l for x less than 0, u_r for x at least 0 (the point 0 is null).
- riemannRarefaction and fluxDerivInv: fluxDerivInv F is invFun of deriv F, which under the hypotheses is the genuine two-sided inverse (deriv F is strictly increasing and onto R since F'' at least theta); the three-case formula agrees with (56), continuous across the rays because G(F'(u_l)) = u_l and G(F'(u_r)) = u_r.
- SatisfiesEntropyCondition: there is C at least 0 with u(x+z,t) - u(x,t) at most C/t z for all x, t greater than 0, z greater than 0: this is Evans' (36) verbatim (C at least 0 is harmless).

## Verification of the statement

Profile u~ = clamp of G to [u_l, u_r] is continuous, bounded between u_l and u_r and (1/theta)-Lipschitz (G is the inverse of an increasing map with slope at least theta). Hence u(x,t) = u~(x/t) is continuous on t greater than 0 and the one-sided bound holds with 1/theta. In each of the three sectors u solves u_t + F(u)_x = 0 classically (self-similar computation of p. 155), the sectors meet continuously, boundary fluxes cancel across the two rays and u(x,epsilon) tends to g(x) boundedly for x not 0, giving the integral identity. All four conclusions are true. Constants: C = 1/theta. Vacuity: F(z) = z^2/2, theta = 1, u_l = 0, u_r = 1.

Verdict: PASS
