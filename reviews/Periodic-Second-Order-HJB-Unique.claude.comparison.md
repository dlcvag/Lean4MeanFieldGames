# Fidelity audit (claude, claude-audit-2): Periodic-Second-Order-HJB-Unique

## Premises (from the source, before the Lean)

Gomes, Pimentel and Voskanyan 2016, Chapter 3, Section 3.1, Proposition 3.1 (printed p. 19, text read): if u : T^d x [0,T] to R satisfies -u_t + H(x,Du) - Delta u at least 0 in T^d x [0,T) (classical supersolution), v satisfies the same with at most 0, and u is at least v at t = T, then u is at least v in T^d x [0,T). Proof: u_delta = u + delta t, the difference has a minimum point (x_delta, t_delta) with t_delta greater than 0; if t_delta is less than T then (u_delta)_t is at least v_t, the gradients agree, Laplacian of the difference at least 0, contradicting the strict inequality (the Hamiltonian terms cancel because the gradients agree); so the minimum is at T; let delta tend to 0. The note's statement is a corollary-type generalization: viscosity nu at least 0 instead of 1, forcing V(t,x) and time-dependent Hamiltonian H(t,x,p) with no regularity or convexity assumed on H, two solutions with equal terminal data coincide. The Fidelity states it is a "corollary of Proposition 3.1".

## Proof sketch (own, to confirm the generalization)

Let w = u1 - u2, C^2, periodic in x on [0,T], so w attains its max and min over [0,T] x cell. Suppose max w greater than 0, attained at (t0, x0), t0 less than T since w(T) = 0. Put w_eps = w - eps (T - t): (w_eps)_t = w_t + eps, and -(w_eps)_t - nu Delta w_eps + [H(t,x,Du1) - H(t,x,Du2)] = -eps. At a maximum point of w_eps (any such lies at some t0 less than T, for small eps), D w_eps = D w = 0 gives Du1 = Du2, hence the H terms cancel because H depends only on (t,x,p); (w_eps)_t is 0 (t0 in (0,T)) or at most 0 (t0 = 0, endpoint maximum), and Delta w_eps at most 0. So the left side is at least 0, contradicting -eps less than 0. Hence max w at most 0 (w_eps max at T would give w at most eps T); by symmetry w = 0. This uses only that H is a function of (t,x,Du), so no hypothesis on H beyond being a function is needed, and nu at least 0 enters only through the sign of nu Delta w at a maximum. The statement is true as written.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| d natural number | source | Torus dimension |
| T real, 0 less than T | source | Final time T greater than 0 |
| nu real, 0 at most nu | ruled | The source has Delta with coefficient 1; nu at least 0 is a generalization of the diffusion coefficient; section 14 (a parameter where no geometry enters), proof above |
| H : R to R^d to R^d to R, arbitrary | ruled | Generalizes H(x,p) to H(t,x,p); the proof above only uses that H is a function of its arguments; section 14, proof above |
| V, u1, u2 functions | source | Forcing and solutions (V stands for the coupling term; the source's H(x,Du) absorbs it) |
| spatial slices u_k(t,.) Z^d-periodic for t in [0,T] | source | u defined on T^d x [0,T] |
| ContDiff 2 of the uncurried u_k on R x R^d | source | Classical (C^2) solutions of Proposition 3.1 |
| equation holding for all t in [0,T), all x | source | (3.3)/(3.4) in T^d x [0,T) |
| u1(T,.) = u2(T,.) | source | Equal terminal data (the proposition's u at least v at T, applied both ways) |

## Theorem verdicts

Conclusion: u1 = u2 on [0,T] x R^d (the source gives only [0,T) for the one-sided comparison; equality at T is the hypothesis). Constants: none. Junk: deriv in time is of a C^2 function (genuine), spatial Laplacian and gradient of a C^2 function (genuine); no integrals or division. Vacuity: u1 = u2 = 0, H = 0, V = 0 satisfy the hypotheses; non-trivial solutions exist for H = 0, V = 0, nu = 1 (any solution of the backward heat equation). No argument-free Prop.

Verdict: PASS
