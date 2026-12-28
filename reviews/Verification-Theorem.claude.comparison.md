# Fidelity audit (claude, claude-audit-2): Verification-Theorem

## Premises (from the source, before the Lean)

Gomes, Pimentel and Voskanyan 2016, Section 1.1.1, Theorem 1.1 (Verification Theorem), printed pp. 10-11 (text read). Setting: a Lagrangian L~(x,v,t) uniformly convex in v (the example (1.5) is |v|^2/2 - V + F~), trajectories x solving x' = v with x(t) = x, controls v in the admissible class W (the infimum in (1.6) is over all controls in W; the book works with bounded measurable controls), cost J(v;x,t) = integral from t to T of L~(x(s),v(s),s) ds + u_T(x(T)), value function u(x,t) = inf of J over W. Hamiltonian H~(x,p,t) = sup over v of (-p.v - L~(x,v,t)) (1.7), the maximum attained at a unique v* = -D_p H~(x,p,t) (1.8). Theorem 1.1: if u~ in C^1(R^d x [t0,T]) solves the Hamilton-Jacobi equation (1.9) -u_t + H~(x, D_x u, t) = 0 with u~(x,T) = u_T(x) (1.11), and v*(t) = -D_p H~(x*(t), D_x u~(x*(t),t), t) with x* solving the trajectory equation, then v* is an optimal control and u~ equals the value function. Proof: along any trajectory u~(x(T),T) = integral of (D_x u~ . v + u~_s) ds + u~(x(t),t) (1.13); by (1.7) D_x u~.v is at least -H~ - L~ with equality for v = v* (1.12), which gives (1.14) u~(x,t) at most the cost, with equality at v*.

## Source against note

The note abstracts the Legendre structure of L~ and H~ (pointwise upper bound, attainment, differentiability of H in the momentum) in place of uniform convexity and the supremum formula, and restricts the admissible class from the book's controls W to continuous controls v on [t,T] with C^1 trajectories (the cost set is over pairs (x,v) with x differentiable within [t,T] and v continuous). Both are named: the Statement defines the cost set over continuous v, and the Fidelity section says the source formulates the problem over L-infinity controls and that "here the admissible class is taken to be continuous controls"; it also notes that existence of the feedback pair (x*,v*) is assumed, as in the source. The note therefore proves the theorem for the smaller class of controls (so inf over continuous controls, not over all of W), a stepping stone to the source's value-function statement, and says so.

## Own verification of the statement

(1) Maximizer identification: if v-hat attains the supremum at p then q to H(x,q,s) - (-q.v-hat - L(x,v-hat,s)) is at least 0 with minimum 0 at q = p; H is differentiable at p, so the gradient of this function vanishes there: D_p H(x,p,s) = -v-hat. Hence the feedback v*(s) = -D_p H is the maximizer, giving L(x*,v*,s) = -p.v* - H with p = D_x u(x*,s). (2) Along any admissible (x,v), s to u(x(s),s) has derivative D_x u.v + u_t within [t,T] (chain rule for a C^1 function on R^d x [t0,T], a set with unique differentiability), and the HJ equation says u_t = H(x, D_x u, s). Since H is at least -p.v - L, this derivative is at least -L(x,v,s); integrating (L is continuous and x, v are continuous, so the integrand is continuous) gives u(x(T),T) - u(x0,t) at least minus the integral of L, i.e. u(x0,t) at most the cost, because u(.,T) = u_T. (3) For (x*,v*) the inequality is an equality, so u(x0,t) equals the cost of (x*,v*) and is the least element of the cost set, hence its infimum (the set is nonempty and bounded below by u(x0,t)). t = T gives the trivial identity. All four conclusions are true as stated.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| d natural number, t0 less than T, t in [t0,T] | source | Time interval [t0,T] and starting time t |
| L, H : R^d to R^d to R to R; L continuous on R^d x R^d x [t0,T] | ruled | Source has the specific uniformly convex L~ and H~ its Legendre transform; the note takes the pointwise Legendre properties as hypotheses and joint continuity of L so integrals exist; section 14 and the proof above (only these properties are used); plan.md section 7 restricted-statement paragraph (decided 22 November 2026) for the stepping-stone reading |
| hH_le, hH_att: H is an upper bound and attained (a maximum, not just a supremum) | source | (1.7) with the maximum attained at a unique v* (the book's (1.7)-(1.8)) |
| hH_diff: q to H(x,q,s) differentiable at every p | source | D_p H~ exists, used in (1.8) and (1.10); implied by the source's smooth uniformly convex setting |
| u of class C^1 on R^d x [t0,T], the HJ equation for all x and s in [t0,T] with the derivative in time taken within [t0,T], u(.,T) = u_T | source | Theorem 1.1: u~ in C^1(R^d x [t0,T]) solving (1.9) with (1.11) |
| xStar, vStar with x*(t) = x0, v* continuous, x* with derivative v* within [t,T] and the feedback law | ruled | The source's feedback pair solves the trajectory equation with controls in W; here continuous controls and C^1 trajectories (the class of the cost set); restricted class, plan.md section 7 restricted-statement paragraph (decided 22 November 2026); existence of the pair is assumed, as in the book |
| admissible pairs (x,v): x(t) = x0, v continuous on [t,T], x differentiable within [t,T] with derivative v | ruled | Same restriction: continuous controls instead of all of W; named in the Statement and Fidelity section; plan.md section 7 restricted-statement paragraph (decided 22 November 2026) |

## Theorem verdicts and junk values

Conclusions: the value identity, the optimality inequality over the admissible class, IsLeast and the sInf identity (proved with nonemptiness and a lower bound, so no sInf junk). Junk values: derivWithin and gradient are of C^1 or differentiable functions (genuine), the interval integrals have continuous integrands, no division. Constants: none. Vacuity: L = |v|^2/2, H = |p|^2/2, u = 0, u_T = 0, x*(s) = x0, v* = 0. The Lean statement equals the challenge in Challenges.PDEBase.Control.Verification.

Verdict: PASS
