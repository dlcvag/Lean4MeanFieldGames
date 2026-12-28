# Claude audit of Approx-Differentiable-At

## Premises (source first)
Evans-Gariepy Def 6.1 (p.262): f : R^n -> R^m is approximately differentiable at x if there is a linear L with ap lim_{y->x} |f(y)-f(x)-L(y-x)|/|y-x| = 0, where the approximate limit (Def 1.27) means: for every eps > 0 the density at x of {y : |g(y)-t| >= eps} is zero, i.e. L^n(B(x,r) cap {...})/L^n(B(x,r)) -> 0 as r -> 0+. Equivalently (their (star)): for every eps > 0, density of {y : eps|y-x| < |f(y)-f(x)-L(y-x)|} at x is 0.

## Binder table (definition)
| Binder or hypothesis | Classification | Why |
|---|---|---|
| n m : N | source |  |
| f : EuclideanSpace R (Fin n) -> EuclideanSpace R (Fin m) | source |  |
| x : EuclideanSpace R (Fin n) | source |  |
| exists L : continuous linear map | source | every linear map on R^n is continuous |
| closed balls as the density base | standing | the source's B(x,r) is closed |

## Definition verdicts
- Body: exists L, HasApproxFDerivAt f L x, with the (star) form: for every eps > 0 the ratio volume(closedBall x r cap {eps ||y-x|| < ||f y - f x - L(y-x)||}) / volume(closedBall x r) tends to 0 along nhdsWithin 0 (>0). Matches Def 6.1 with the equivalent non-quotient form, avoiding division by zero at y = x.
- Carrier/type: Prop. f and L between Euclidean spaces, Euclidean norms as in the source.
- Representatives: the definition is pointwise in f, as in the source (f(x) enters); invariance under a.e. modification away from x holds and is not needed.
- Characterizes the source's notion: yes, it is the source's definition itself. Division: the denominator volume(closedBall x r) is positive and finite for r > 0, so no junk value arises in ENNReal division; n = 0 gives the point mass ball and the set is empty, so every f is approximately differentiable at the unique point, which agrees with the source (differentiable trivially).
- Arbitrary choice: none; only an existential quantifier, no Classical.choose.

## Mechanical warnings
No Prop with no arguments.

Verdict: PASS
