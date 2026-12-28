# Fidelity audit (claude): Wave-Finite-Propagation-One-Dimensional

## Premises from the source
Evans 2010, section 2.4.3, Theorem 6 (Finite propagation speed), printed p. 84, with the cone defined on p. 83. In n dimensions: if u in C^2(R^n x [0,infinity)) solves u_tt - Delta u = 0 and u = u_t = 0 on the ball B(x0,t0) x {t = 0}, then u = 0 within the cone C = {(x,t) : 0 <= t <= t0, abs(x - x0) <= t0 - t}. The proof is by the energy method on shrinking balls.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| dimension n = 1 (u : R x R -> R) | ruled | restricted case, a stepping stone: decided by the owner on 22 November 2026 (restricted statements ruling, plan.md section 7 Review rules); the title says "One-Dimensional", the Statement is for one space variable, and the Fidelity section states that Evans proves n dimensions by energy and that this note is the n = 1 specialization; it does not count as the source's Theorem 6 |
| x0 in R and t0 > 0 | source | the center and radius of the ball (interval) |
| u in C^2 on the closed half-space R x [0,infinity) (ContDiffOn 2 on univ x Ici 0) | source | u in C^2(R^n x [0,infinity)) |
| hpde: u_tt = u_xx for t > 0 (derivatives within the half-space) | source | the wave equation |
| u(x,0) = 0 on the open interval (x0 - t0, x0 + t0) | source | u = 0 on the ball at t = 0 (open ball, as the interval) |
| u_t(x,0) = 0 on the open interval (derivative within the half-space, one-sided at t = 0) | source | u_t = 0 on the ball at t = 0 |
| conclusion: for 0 <= t <= t0 and abs(x - x0) <= t0 - t, u(x,t) = 0 | source | u = 0 in the closed backward cone |

## Own check of the mathematics (n = 1)
From u_tt = u_xx and C^2 regularity, (d_t - d_x)(u_t + u_x) = 0 and (d_t + d_x)(u_t - u_x) = 0 on t > 0 (and by continuity up to t = 0), so p = u_t + u_x is constant along the lines x + t = const and q = u_t - u_x along x - t = const. At t = 0, u = 0 on the open interval gives u_x = 0 there and u_t = 0 by hypothesis, so p = q = 0 on the interval and, by continuity of the derivatives, also at its endpoints. For (x,t) in the closed cone, x + t lies in [x0 - t0, x0 + t0] and x - t in the same interval's closure, hence p(x,t) = p(x+t,0) = 0 and q(x,t) = q(x-t,0) = 0 (the characteristics stay in the closed cone), thus u_t = u_x = 0 on the cone; the cone is connected and u(x0,0) = 0, so u = 0 on the cone. The statement is true as written.

## Note against Lean
Lean: ContDiffOn 2 u (univ x Ici 0), hpde with waveDt (waveDt u S) S (x,t) = waveDx (waveDx u S) S (x,t) for t > 0 where waveDx and waveDt are fderivWithin on S = univ x Ici 0 applied to (1,0) and (0,1); S has unique differentiability so these are genuine derivatives at points of S (and the second derivatives are genuine since u is C^2 on S); initial data on the open interval (Ioo), conclusion for t in Icc 0 t0 and abs (x - x0) <= t0 - t. All matches the Statement. No junk values: derivatives are of a C^2 function on a set with unique derivatives; no division or integral.

Verdict: PASS
