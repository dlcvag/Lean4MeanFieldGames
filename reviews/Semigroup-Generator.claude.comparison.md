# Fidelity audit (claude): Semigroup-Generator

## Premises from the source
Evans 2010, section 7.4.1, Definitions (8)-(9) (p. 435). For a family {S(t)}_{t >= 0} of bounded linear operators on a Banach space X (a semigroup), the generator A is defined by D(A) = {u in X : lim_{t -> 0+} (S(t)u - u)/t exists in X} and A u = that limit. The definition makes sense for any family of operators; the semigroup axioms are used only to prove properties of A.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| X real normed space (no completeness) | ruled | section 14 generalization of Banach space: the definition uses only the norm topology and linearity; on Banach spaces it is Evans' definition |
| S : R -> L(X,X), no semigroup axioms | typing | Lean needs a total function, values for t <= 0 are never used (the filter is t -> 0+); semigroup hypotheses are not needed to define the operator, as the note says |
| domain: u such that exists v with t^{-1}(S t u - u) -> v along nhdsWithin 0 (Ioi 0) | source | D(A) |
| action: A u = the limit | source | A u; the limit is unique (X Hausdorff, filter nontrivial) so choose is not an arbitrary choice |

## Note against Lean
semigroupGenerator S is a LinearPMap whose domain is the set of u for which the right-hand limit exists. It is a submodule (limits add and commute with scalars, using linearity of each S t, proved in the definition) and the map u -> choose limit is linear by uniqueness of limits (tendsto_nhds_unique along the NeBot filter nhdsWithin 0 (Ioi 0)). The companion theorem mem_semigroupGenerator_graph_iff states exactly the note's graph characterization: (u,v) in the graph iff t^{-1}(S t u - u) -> v as t -> 0+. t^{-1} is scalar multiplication by the real inverse for t > 0, which is the true vector division; t = 0 is excluded by the filter, so the junk 1/0 = 0 never enters.

## Definition verdicts
Body: correct. Type: X partial linear map X (Mathlib LinearPMap = unbounded operator with explicit domain). Representatives: none (the family S is a function, values only used for t > 0). Characterizes the source: yes, it is the source definition. Arbitrary choice: choose is used for the value on the domain, but it is determined uniquely (and the graph theorem confirms it).

Verdict: PASS
