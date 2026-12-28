# Fidelity audit (claude): Has-Approx-FDeriv-At

## Premises from the source
Evans and Gariepy 2015, Definition 6.1 (section 6.1.3) and Definition 1.27. f : R^n -> R^m (no regularity), x in R^n. f is approximately differentiable at x if there is a linear L : R^n -> R^m with ap lim_{y->x} |f(y)-f(x)-L(y-x)|/|y-x| = 0, where ap lim = l means: for each eps > 0, L^n(B(x,r) intersect {|g - l| >= eps}) / L^n(B(x,r)) -> 0 as r -> 0 (B(x,r) is the closed ball in that book). L is unique (Theorem 6.3).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| n m : N (dimensions) | source | R^n to R^m, as in the source; n = 0 harmless (ball is a point, volume 1) |
| f : R^n -> R^m, no hypothesis | source | Definition 6.1 allows arbitrary f |
| L : continuous linear map | typing | source says linear; in finite dimensions every linear map is continuous, so this is the same class of maps |
| x : R^n | source | the point |
| eps > 0 (inside the definition) | source | "for each eps > 0" of Def 1.27 |

## Note against source
The note states exactly the eps-density condition with the multiplicative form eps*norm(y-x) < norm(f y - f x - L(y-x)), the standard way of writing the approximate limit of the difference quotient without dividing by 0 at y = x. The set {q > eps} differs from {q >= eps} of Definition 1.27 only by changing eps, since the condition is for all eps. The point y = x is never in the set (0 < 0 false), so nothing is lost by dropping the punctured quotient. Closed balls, Lebesgue measure and r -> 0+ match the source.

## Note against Lean (AnalysisBase.Lp.HasApproxFDerivAt)
Lean: forall eps > 0, Tendsto (r -> volume(closedBall x r intersect {y | eps*norm(y-x) < norm(f y - f x - L(y-x))}) / volume(closedBall x r)) (nhdsWithin 0 (Ioi 0)) (nhds 0). The target is in ENNReal and the filter is r -> 0+, as the source. Norms are Euclidean on EuclideanSpace; equivalent to any norm for this notion. For r > 0 the closed ball has positive finite measure, so the ENNReal quotient is the true ratio (no division-by-zero junk, no top/top); the junk value of x/0 only occurs for r <= 0, which the filter ignores.

## Definition verdicts
- Body: correct. Carrier/type: Prop, relational (no ap Df junk function). Independent of representatives: f is a pointwise function and the condition is about measures of sets, so changing f on a null set does not change the property even though f(x) matters (as in the source). Characterizes the source concept: yes, it is the source definition itself. No arbitrary choice.

## Vacuity and junk
Satisfied by every Frechet differentiable f. No fderiv, integral or division junk is used. The note's remark about avoiding total ap Df is accurate.

## Mechanical warnings
No Prop with no arguments in the closure.

Verdict: PASS
