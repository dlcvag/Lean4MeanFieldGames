# Audit of Scorza-Dragoni (claude)

## Premises from the source (Ekeland-Temam 1999, Ch. VIII, Sec. 1.3, Scorza-Dragoni theorem, printed p. 235; Def. 1.2 p. 234; setting p. 231)
Omega open in R^n with Lebesgue measure, B a Borel subset of R^p, f : Omega x B -> extended reals. f is Caratheodory (measurable in x, continuous in y, for a.e. x) if and only if for every compact K0 ⊆ Omega and eps > 0 there is a compact K_eps ⊆ K0 with |K0 \ K_eps| <= eps on which f is jointly continuous.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| n, m : N | typing | R^n, R^m |
| Omega, hΩ : MeasurableSet Omega, hΩ_fin : volume Omega ≠ top | ruled | plan.md sec. 7, ruling of 22 Nov 2026 (stepping stone): a Borel set of finite measure instead of the source's open Omega with compact K0; the Statement names it; the source's compact-K0 form follows by taking Omega := K0 (compact hence Borel and finite measure) (decided by the owner, plan.md section 7 / section 14) |
| f : R^n x R^m -> R (everywhere defined) | ruled | same ruling: real values and B = R^m, restriction of the source's extended-real f on Omega x B with B Borel (decided by the owner, plan.md section 7 / section 14) |
| hmeas : forall y, x -> f(x,y) Borel measurable | ruled | same ruling: Borel measurability everywhere in x, stronger than the source's Lebesgue measurability for a.e. data; disclosed (decided by the owner, plan.md section 7 / section 14) |
| hcont : forall x, y -> f(x,y) continuous | ruled | same ruling: continuity at every x, stronger than a.e.; disclosed (decided by the owner, plan.md section 7 / section 14) |
| eps, hε : 0 < eps | source | |

## Note against source
Lean proves one direction only (Caratheodory => large compact set of joint continuity), with strict inequality |Omega \ K| < eps. The note says so, says what the source states (an equivalence on open Omega with Borel B), and that this proves less. The statement is true: x -> f(x,.) is Borel measurable into C(R^m) (compact-open topology, second countable Polish), Lusin's theorem for Borel measurable maps into a second-countable space on a finite measure Borel set gives compact K with small loss on which the map is continuous, and evaluation C(R^m) x R^m -> R is jointly continuous for the compact-open topology, giving joint continuity of f on K x R^m. As a restricted case it does not count as the source's theorem.

## Vacuity / junk values
Satisfiable (f = 0, Omega = a ball). Measure of a Borel set; no junk integral/fderiv/division. ContinuousOn f (K ×ˢ univ) is the genuine joint continuity on the product.

## Mechanical warnings
None.

Verdict: PASS
