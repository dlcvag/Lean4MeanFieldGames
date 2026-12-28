# Fidelity audit (claude): Periodic-Second-Order-HJB-Comparison

## Premises from the source
Gomes, Pimentel and Voskanyan 2016, Chapter 3, Proposition 3.1 (printed p. 19). Setting: T^d x [0,T], H(x,p) autonomous, viscosity coefficient 1. u : T^d x [0,T] -> R solves -u_t + H(x,Du) - Delta u >= 0 in T^d x [0,T), v solves -v_t + H(x,Dv) - Delta v <= 0 there, both "smooth enough" (classical), and u >= v at t = T. Conclusion: u >= v on T^d x [0,T). The proof uses the perturbation u + delta t and a minimum point of u_delta - v on the compact set T^d x [0,T].

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N | source | dimension of the torus |
| T with 0 < T | source | terminal time of T^d x [0,T] |
| nu with 0 <= nu | ruled | section 14 generalization of the source's coefficient 1 on the Laplacian to any nu >= 0; sketch: at a positive maximum point (t0,y0) of w = u1 - u2 - delta (T - t) the gradient of u1 - u2 vanishes and Delta (u1 - u2) <= 0, so nu Delta (u1 - u2) <= 0 for nu >= 0 and the contradiction of the proof persists (given below) |
| H : R -> R^d -> R^d -> R, no regularity | ruled | section 14 generalization of autonomous H(x,p) to time-dependent H(t,x,p): the proof only evaluates H at the same arguments (t0, y0, Du1 = Du2) on both sides, so no regularity of H is needed; sketch below |
| u1 u2 spatially Z^d-periodic for t in [0,T] | source | functions on T^d |
| u1 u2 in C^2(R x R^d) | source | "smooth enough" classical functions; C^2 on the whole space is a convenient way to say C^2 up to the boundary t = 0 and t = T (a C^2 function on the closed cylinder extends), so the time derivative and Laplacian are genuine derivatives everywhere |
| hsub: inequality for t in [0,T), all x, in the pairwise form L u1 <= L u2 | source | the source's pair u (supersolution, here u2) and v (subsolution, here u1) satisfy L v <= 0 <= L u, which implies this pairwise inequality; the pairwise form is the source's hypothesis in the strict form that the proof actually subtracts (3.6) |
| hT_le: u1(T,x) <= u2(T,x) | source | v <= u at t = T |
| conclusion u1 <= u2 on [0,T] x R^d | source | u >= v in T^d x [0,T) and equal at T by hypothesis |

## Proof sketch of the general statement (needed for the ruled rows)
Suppose u1(t1,y1) - u2(t1,y1) = eps > 0. Let delta = eps/(2(T+1)) and w(t,y) = u1 - u2 - delta (T - t), periodic in y on [0,T], continuous, hence attaining its maximum at some (t0,y0) in [0,T] x [0,1]^d. Since w(t1,y1) >= eps - delta T > 0 and w(T,.) <= 0, we have w(t0,y0) > 0 and t0 < T. At the maximum: D(u1 - u2)(t0,y0) = 0 (interior in space), Delta(u1 - u2)(t0,y0) <= 0 (second order condition), and the right-hand slope gives d_t(u1 - u2)(t0,y0) + delta <= 0 (C^1 in t, with equality-or-less at t0 = 0, equality in the interior of (0,T)). So Du1 = Du2 at (t0,y0), hence H(t0,y0,Du1) = H(t0,y0,Du2), and the left side minus the right side of hsub equals -d_t(u1-u2) - nu Delta(u1-u2) >= delta > 0 for nu >= 0, contradicting hsub at t0 in [0,T). So no point with u1 > u2 exists. This is exactly the source's argument with a different barrier (the note correctly observes that delta/t of some formulations is singular at t = 0).

## Note against Lean
The Lean theorem has the hypotheses listed and conclusion for all t in Icc 0 T and all x. spatialLaplacian (u t) x is the sum of partialDeriv i (partialDeriv i (u t)) x and spatialGrad the vector of partialDeriv; both are genuine because u t is C^2 as a slice of a jointly C^2 function, so fderiv is not at a junk value. deriv (fun s => u s x) t is genuine since u is C^1. Periodicity is on the integer lattice (IsPeriodic uses all k in Z^d). The conclusion is for all x in R^d, equivalent to the torus statement by periodicity. Vacuity: satisfiable (u1 = u2 = 0). Constants: none, qualitative.

Verdict: PASS
