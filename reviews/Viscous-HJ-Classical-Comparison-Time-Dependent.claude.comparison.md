# Fidelity audit (claude): Viscous-HJ-Classical-Comparison-Time-Dependent

## Premises from the source
Gomes, Pimentel and Voskanyan 2016, Chapter 3, section 3.1, Proposition 3.1 (printed p. 19; read from the text): u : T^d x [0,T] -> R with -u_t + H(x,Du) - Delta u >= 0 on T^d x [0,T) (supersolution), v with -v_t + H(x,Dv) - Delta v <= 0 (subsolution), both classical ("smooth enough"), u >= v at t = T; then u >= v in T^d x [0,T). The proof perturbs u by delta t, takes a minimum point of u_delta - v over T^d x [0,T), shows it lies at t = T by contradiction, and lets delta -> 0. The note places this in the time-dependent setting H(x,t,p) (the book uses time-dependent Hamiltonians in Remark 5.3 and later propositions).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N, T > 0 | source | dimension of the torus and horizon |
| epsilon >= 0 | ruled | section 14 generalization of the source's viscosity 1 (and of the first-order case epsilon = 0) to any epsilon >= 0; sketch in the next section |
| H : R^d -> R -> R^d -> R, arbitrary | ruled | section 14 generalization of autonomous H(x,p) to time-dependent H(x,t,p) with no regularity; sketch: at the contradiction point both operators are evaluated at the same (x,t) with the same gradient, so H cancels exactly |
| u v continuous on R^d x [0,T] and Z^d-periodic in x for t in [0,T] | source | functions on T^d x [0,T], continuous up to t = 0 and T |
| u(.,t), v(.,t) C^2 on R^d for t in (0,T); u(x,.), v(x,.) differentiable at t in (0,T) | source | classical regularity ("smooth enough"); only two-sided derivatives in the interior (0,T) are needed (a weakening of the source's smoothness up to the boundary) |
| hpde: Lv <= Lu on (0,T) where L w = -w_t + H(x,t,Dw) - epsilon Delta w | source | the sub/supersolution inequalities of the source, combined into the single inequality that is actually used |
| hT_le: v(x,T) <= u(x,T) | source | u >= v at t = T |
| conclusion v <= u on R^d x [0,T] | source | u >= v on T^d x [0,T) (and equal at T by hypothesis, at t = 0 by continuity) |

## Proof sketch of the general statement
Fix delta > 0 and set w(x,t) = v - u - delta/t on R^d x (0,T]; it is continuous, periodic in x, tends to minus infinity as t -> 0+, so it attains its maximum over (0,T] x [0,1]^d (compactness and periodicity). Suppose some v - u > 0 at a point (x1,t1) with t1 in (0,T]; then for delta small w(x1,t1) > 0 and the maximum is positive; at t = T, w(x,T) = v(x,T) - u(x,T) - delta/T < 0, so the maximizer (x0,t0) has t0 in (0,T). There: D(v - u) = 0 and Delta(v - u) <= 0 (spatial maximum of a C^2 function), and the time derivative is zero (interior maximum in t): (v - u)_t + delta/t0^2 = 0. So Dv = Du, hence H(x0,t0,Dv) = H(x0,t0,Du) whatever H is, and (Lv - Lu)(x0,t0) = -(v-u)_t - epsilon Delta(v - u) >= delta/t0^2 > 0 for epsilon >= 0, contradicting hpde. Hence v - u <= delta/t on (0,T] for every delta > 0 (if v - u > delta/t somewhere positive we get the contradiction above with a smaller delta), so v <= u on (0,T], and at t = 0 by continuity. So the statement is true.

## Note against Lean
Lean: the same hypotheses and conclusion, with partialDeriv of C^2 slices (genuine) for the gradient and Laplacian and deriv at t in (0,T) where differentiability is assumed (genuine). The conclusion: for all x and t in [0,T]. Not a weak target. Vacuity: constants satisfy the hypotheses.

Verdict: PASS
