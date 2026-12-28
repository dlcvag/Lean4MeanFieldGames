# Fidelity audit (claude): Riemann-Problem-Shock-Solution

## Premises from the source
Evans 2010, section 3.4.4, Theorem 4 (Solution of Riemann's problem) (i), pp. 153-154: F smooth and uniformly convex (F'' >= theta > 0), u_l > u_r: the unique entropy solution of Riemann's problem is the shock u(x,t) = u_l for x/t < sigma and u_r for x/t > sigma, sigma = (F(u_l) - F(u_r))/(u_l - u_r). Section 3.4.1 (17): Lax's shock inequalities F'(u_r) < sigma < F'(u_l). Entropy solution (section 3.4.3 (36)): an integral solution with u(x+z,t) - u(x,t) <= C(1 + 1/t) z for all x, t > 0, z > 0 and some C.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| F : R -> R of class C^2 | source | Evans assumes smooth; C^2 is a weakening of the hypothesis and all that is used (F'' exists and is bounded below) |
| theta > 0 with F'' >= theta on all of R | source | uniform convexity |
| u_l u_r with u_r < u_l | source | compressive (shock) case |

## Note against source
Conclusions: (1) the shock is an integral solution with Riemann datum (source: part of "entropy solution"); (2) the entropy condition; (3) Lax's inequalities (source: verified in the proof of Theorem 4 and used for admissibility). The note omits the source's uniqueness claim, which depends on Theorem 3 of section 3.4.3 (not in the library); the Fidelity section says so plainly, and the Statement does not claim uniqueness, so it is a stepping stone that proves less than Theorem 4(i). It does not count as the source theorem (the inventory row stays open). The weaker-smoothness hypothesis C^2 is harmless. The entropy condition in the Lean definition is u(x+z,t) - u(x,t) <= C/t z with C >= 0, which implies Evans' C(1 + 1/t) z, so the conclusion is at least as strong; for the shock, C = 0 works since the profile is nonincreasing in x (u_l > u_r). Lax: sigma is the mean value of F' on [u_r, u_l] (mean value theorem on F, so there is c in (u_r,u_l) with F'(c) = sigma), and F' is strictly increasing since F'' >= theta > 0, giving F'(u_r) < sigma < F'(u_l). The integral-solution part is the Rankine-Hugoniot iff of the companion note with x0 = 0 and this sigma (RH holds identically since sigma(u_l - u_r) = F(u_l) - F(u_r); the data g = riemannInit satisfies g = u_l for x < 0 and u_r for x > 0, and u = riemannShock satisfies the pointwise conditions with x/t < sigma iff x < sigma t for t > 0).

## Note against Lean
Lean: ContDiff 2 F, 0 < theta, for all z theta <= deriv (deriv F) z, u_r < u_l. Conclusion: IsIntegralSolution F (riemannInit u_l u_r) (riemannShock F u_l u_r), SatisfiesEntropyCondition (riemannShock ...), deriv F u_r < (F u_l - F u_r)/(u_l - u_r) and that < deriv F u_l. Division by u_l - u_r: nonzero since u_r < u_l, so no division-by-zero junk. deriv (deriv F) is genuine since F is C^2. The riemannShock formula divides x by t, junk at t = 0, which is irrelevant (everything is on t > 0). Hypotheses satisfiable (F = z^2/2).

Verdict: PASS
