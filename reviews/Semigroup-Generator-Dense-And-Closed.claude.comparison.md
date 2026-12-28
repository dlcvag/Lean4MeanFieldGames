# Audit of Semigroup-Generator-Dense-And-Closed (claude)

## Premises from the source (Evans, PDE, 2nd ed., Sec. 7.4.1, Theorem 2 on the generator, printed pp. 435-436)
X real Banach space, {S(t)} a contraction semigroup with generator A (D(A) = {u : lim_{t->0+} (S(t)u - u)/t exists}, Au that limit). Then D(A) is dense in X and A is a closed operator.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| X, NormedAddCommGroup, NormedSpace R, CompleteSpace | source | real Banach space |
| S : R -> X →L[R] X, hS : IsContractionSemigroup S | source | contraction semigroup (approved definition) |

## Note against source
Conclusion: Dense (semigroupGenerator S).domain ∧ (semigroupGenerator S).IsClosed, where the generator is a Mathlib LinearPMap whose domain is {u : exists v, t^{-1}(S t u - u) -> v along nhdsWithin 0 (Ioi 0)} and whose value is that limit (unique in a Hausdorff space; the .choose is harmless, no arbitrary choice). IsClosed for a LinearPMap means closed graph in X x X, the source's notion of a closed operator. Both claims of the source are present; nothing weakened or restricted.
Proof check (note's sketch): Bochner averages t^{-1} int_0^t S(s)u ds lie in D(A) and tend to u, giving density; closedness from S(t)u_k - u_k = int_0^t S(s) A u_k ds passed to the limit. True for contraction (indeed any C_0) semigroups on a Banach space.

## Vacuity / junk values
Satisfiable (S = id gives A = 0 with domain X). No junk values: the limit defining the generator is a genuine limit in the nontrivial filter nhdsWithin 0 (Ioi 0); no division by zero (t^{-1} with t > 0 on the filter).

## Mechanical warnings
None (the definitions in the closure take arguments).

Verdict: PASS
