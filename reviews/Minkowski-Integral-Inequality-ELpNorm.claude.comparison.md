# Claude audit of Minkowski-Integral-Inequality-ELpNorm

## Premises (source first)
Folland Thm 6.19(a)-(b) (Minkowski's integral inequality): (X,mu), (Y,nu) sigma-finite, 1 <= p <= infinity, F >= 0 jointly measurable. Then || int F(.,y) dnu(y) ||_{L^p(mu)} <= int || F(.,y) ||_{L^p(mu)} dnu(y), as an inequality in [0,infty]. For p < infinity this is part (a); for p = infinity the same inequality for nonnegative F holds without finiteness hypotheses.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| alpha beta measurable spaces, mu, nu | source |  |
| SigmaFinite mu, SigmaFinite nu | source |  |
| p : ENNReal, hp : 1 <= p | source |  |
| F : alpha -> beta -> ENNReal | source |  |
| hF : Measurable (uncurry F) | source | joint measurability |

## Source against note / Lean
Conclusion eLpNorm (x |-> lintegral_y F x y) p mu <= lintegral_y eLpNorm (x |-> F x y) p mu, in ENNReal, for every p in [1, infinity] including p = infinity. Own check of p = infinity: let g(y) = ess sup_x F(x,y); by Tonelli (sigma-finite) F(x,y) <= g(y) for a.e. y for a.e. x, so int F(x,y) dnu <= int g dnu for a.e. x, giving ess sup <= int g. The measurability of the right-hand function y |-> eLpNorm (F . y) p mu holds (shown in the note for infinity, Tonelli-type for finite p), and Lean's lintegral is defined for all functions anyway. Statement true as written.

## Vacuity / junk
All quantities are in [0,infinity]; no division, no subtraction, no real conversion, no integrability hypotheses needed. Satisfiable (e.g. product of finite measures).

## Weak targets
Full inequality at every endpoint.

Verdict: PASS
