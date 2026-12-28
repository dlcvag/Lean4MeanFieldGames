# Claude audit of Torus-Rellich-Subsequence-Top

## Premises (source first)
Rellich-Kondrachov endpoint p = infinity on the unit torus (Evans 5.7, Brezis Thm 9.16, endpoint in Evans's remark p.289): W^{1,infinity}(T^d) embeds compactly into C(T^d) hence into L^infinity. Concretely, a sequence bounded in W^{1,infinity} (uniformly bounded and uniformly Lipschitz) has a subsequence converging uniformly (Arzela-Ascoli). Torus replaces the bounded C^1 domain.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N | source |  |
| u : N -> W1p d top | source |  |
| hu : IsBounded (range u) in the maximum graph norm | source |  |

## Source against note / Lean
Conclusion: exists f in Lp R top and strictly monotone phi with value (u (phi n)) -> f in the norm of L^infinity (nhds f in the Lp metric). L^infinity norm convergence is uniform a.e. convergence, as in the endpoint claim. No Sobolev membership of the limit is claimed, and none is needed. True by Arzela-Ascoli: bounded W^{1,infty} elements have Lipschitz representatives with uniform bounds. Hypothesis exactly the boundedness; nothing extra.

## Vacuity / junk
Satisfiable (constant sequence). L^infinity limits are genuine Lp elements. d = 0 trivial (finite-dimensional).

## Weak targets
Full sequential compactness at the endpoint.

Verdict: PASS
