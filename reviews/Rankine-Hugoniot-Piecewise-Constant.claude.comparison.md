# Fidelity audit (claude): Rankine-Hugoniot-Piecewise-Constant

## Premises from the source
Evans 2010, section 3.4.1, equations (10)-(12) and Example 1 (pp. 138-140). Scalar conservation law u_t + F(u)_x = 0 in R x (0,infinity), u = g at t = 0; integral solution means u bounded and, for all test functions v with compact support in R x [0,infinity), the integral over the half-plane of (u v_t + F(u) v_x) plus the integral of g v(.,0) dx is zero. If u is a piecewise C^1 integral solution with a jump across a smooth curve x = s(t), then F(u_l) - F(u_r) = sigma (u_l - u_r) with sigma = s'(t) (the Rankine-Hugoniot condition). Example 1 uses a constant-state jump along a ray and notes the converse.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| F : R -> R, no regularity | source | the flux; the Lean theorem needs no regularity (more general than Evans, who assumes F smooth) |
| g : R -> R, with g = u_l on x < x0 and g = u_r on x > x0 | ruled | the restriction to piecewise constant data and a straight shock line is a stepping stone: decided by the owner on 22 November 2026 (restricted statements ruling, plan.md section 7 Review rules); the title names it ("piecewise-constant waves") and the Fidelity section says Evans treats a general smooth curve x = s(t) |
| u : R -> R -> R with u = u_l left of x0 + sigma t and u = u_r right of it (t > 0) | ruled | decided by the owner on 22 November 2026 (same restricted-statements ruling as the previous row, plan.md section 7 Review rules): constant states and a linear shock x = x0 + sigma t; values on the line are unconstrained (measure zero) |
| u_l u_r x0 sigma real | source | the states, the jump position and the speed |
| hypothesis of the iff: IsIntegralSolution F g u | source | integral solution of the law with datum g |
| conclusion: F(u_l) - F(u_r) = sigma (u_l - u_r) | source | Rankine-Hugoniot condition |

## Note against source and Lean
The statement is an exact biconditional for the straight shock: the Lean theorem is stated as (IsIntegralSolution F g u iff RH). Evans derives only the necessity for a general curve and checks sufficiency in Example 1, so this is a restricted case that proves a bit more than the printed derivation in the restricted setting (both directions). The restriction is plainly named in the title, the Statement (explicit piecewise-constant hypotheses) and the Fidelity section, and it does not count as the source's coverage.

Own check of the identity: with y = x - (x0 + sigma t), the half-plane integral of (u v_t + F(u) v_x) equals u_l times the integral over y < 0 plus u_r times the integral over y > 0, and the FTC on each half-plane gives the boundary contributions at the line and at t = 0, which assemble (together with the datum term, since g = u_l on x < x0 and u_r on x > x0) to (F(u_l) - F(u_r) - sigma (u_l - u_r)) times the integral over t > 0 of v(x0 + sigma t, t) dt. Hence sufficiency is immediate; for necessity pick a nonnegative C^1 compactly supported v positive on the line at some t > 0, so the integral over t is positive and RH is forced. Integrability clauses in IsIntegralSolution hold since u and F(u) are a.e. bounded (equal to u_l, u_r off a null set; measurability of u follows from agreement a.e. with an indicator) and v has compact support. The Lean theorem holds for u_l = u_r trivially (RH then reads 0 = 0 and u is a.e. constant).

Junk values: none in the theorem statement; IsIntegralSolution carries explicit IntegrableOn and Integrable clauses so the integrals are not junk zero. Test functions are C^1 up to the boundary (ContDiffOn on the closed half-plane), equivalent to the book's smooth test functions by density; the C^1 class is at least as large as the smooth class, so the definition implies Evans' notion and conversely.

Verdict: PASS
