# Fidelity audit (claude): Verification-Subsolution-Action-Le

## Premises from the source
Gomes, Pimentel and Voskanyan 2016, section 1.1.1, equations (1.13)-(1.14), printed p. 11 (inside the proof of Theorem 1.1, the verification theorem). For an exact solution u of the backward Hamilton-Jacobi equation -u_t + H(x, Du) = 0 with u(x,T) = u_T, H the Legendre-type transform of the Lagrangian (H(x,p) = sup over v of (-p . v - L(x,v))), and an admissible trajectory with control v (x' = v): d/ds u(x(s),s) = u_t + Du . v >= -L(x(s),v(s)) by the definition of H; integrating gives u(x_0,t) <= integral from t to T of L(x(s),v(s)) ds + u_T(x(T)). The note says (and I confirm) that it isolates this lower-bound step as a standalone result for classical subsolutions.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N, t0 < T | standing | dimension and time interval of the control problem (t0 < T makes [t0,T] a nondegenerate interval so derivWithin is genuine) |
| L : R^d -> R^d -> R -> R with (x,v,s) -> L continuous on R^d x R^d x [t0,T] | standing | Lagrangian; continuity makes the action integrand continuous along continuous controls so the integral is genuine; the source takes L smooth |
| hH_le: -inner p v - L x v s <= H x p s for all x, p, v and s in [t0,T] | source | the Legendre inequality H >= -p.v - L, which is the part of the definition H = sup_v (-p.v - L) that the proof uses (the source has equality, so this is weaker) |
| u C^1 on R^d x [t0,T] (ContDiffOn 1 on univ x Icc t0 T) | source | u classical (C^1) so the chain rule applies |
| hu_sub: -derivWithin (r -> u(x,r)) (Icc t0 T) s + H x (gradient u(.,s) x) s <= 0 | source | backward HJ subsolution inequality; the source's equality (exact solution) is weakened to an inequality, which is what the proof uses |
| hu_term: u(x,T) <= u_T(x) | source | terminal inequality; the source's u(x,T) = u_T(x) is weakened to an inequality |
| x0, t in [t0,T], x and v : R -> R^d, x(t) = x0 | source | the initial point and time, the trajectory and control |
| v continuous on [t,T], x has derivative v(s) within [t,T] at every s in [t,T] | source | admissible control and C^1 trajectory (the source uses L-infinity controls; continuous controls are the classical case, as the Fidelity section says) |

## Proof sketch (project lemma extracted from a step of the source)
For s in [t,T]: d/ds u(x(s),s) = d_t u(x(s),s) + <grad u(x(s),s), v(s)> by the chain rule within [t,T] (u is C^1 on R^d x [t0,T], and s -> (x(s),s) is differentiable within [t,T]). By hu_sub, d_t u >= H(x, grad u, s); by hH_le with p = grad u, H >= -<grad u, v> - L(x,v,s). Hence d/ds u(x(s),s) >= -L(x(s),v(s),s), a continuous function of s. Integrating (fundamental theorem of calculus for the C^1 function s -> u(x(s),s) on [t,T]) gives u(x(T),T) - u(x0,t) >= - integral of L, so u(x0,t) <= integral of L + u(x(T),T) <= integral of L + u_T(x(T)) by hu_term. For t = T both sides reduce to u(x0,T) <= u_T(x0) (integral 0). The statement is true.

## Note against Lean
verification_subsolution_action_le has exactly these hypotheses and conclusion u (x0, t) <= (interval integral of L (x s) (v s) s from t to T) + uT (x T). Junk values: derivWithin on Icc t0 T with t0 < T is genuine; gradient of y -> u(y,s) is genuine since u is C^1 jointly; the integrand s -> L (x s) (v s) s is continuous on [t,T] (x continuous, v continuous, L continuous on the closed region), so interval integrable and the integral is genuine.

## Remark
The Fidelity section says plainly that the note isolates a step of Theorem 1.1 and states the inequality for classical subsolutions with explicit regularity, so it does not claim the printed theorem.

Verdict: PASS
