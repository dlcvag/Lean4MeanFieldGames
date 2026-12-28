# Audit of Contraction-Semigroup (claude)

## Premises from the source (Evans, PDE, 2nd ed., Sec. 7.4.1, Definition (i)-(ii), conditions (4)-(7), printed pp. 434-435)
X real Banach space; a family {S(t)}_{t>=0} of bounded linear operators X -> X is a strongly continuous semigroup if S(0) = I, S(s+t) = S(s)S(t) for s, t >= 0, and t -> S(t)u is continuous on [0, infinity) for each u; it is a contraction semigroup if moreover ||S(t)|| <= 1 for all t >= 0.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| X, NormedAddCommGroup, NormedSpace R | typing | real normed space; completeness (source: Banach) omitted from the predicate, which only generalizes the setting; theorems that need it add CompleteSpace |
| S : R -> X →L[R] X | typing | total function on R in place of a family indexed by [0, infinity); the predicate constrains only t >= 0; values for t < 0 are unconstrained, as the note says |
| map_zero : S 0 = id | source | (4) |
| map_add : forall t, s >= 0, S(t+s) = S t ∘ S s | source | (5) |
| strong_continuous : forall u, ContinuousOn (t -> S t u) (Ici 0) | source | (6) |
| norm_le_one : forall t >= 0, norm(S t) <= 1 | source | (7) |

## Definition verdicts
Body: IsContractionSemigroup extends IsC0Semigroup with the contraction bound, exactly Evans's definition. Carrier/type: Prop on S : R -> X →L[R] X; the free values for t < 0 do not matter since no clause mentions them. Well-defined independently of the values on t < 0: yes (the predicate depends only on S restricted to [0, infinity)). Characterizes the source's notion: yes, it is the definition item by item. No arbitrary choices, no junk values (operator norm of a continuous linear map).

## Vacuity
Satisfiable: S t = id for all t.

## Mechanical warnings
None (Prop with arguments).

Verdict: PASS
