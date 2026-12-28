# Fidelity audit (claude): Yosida-Approximation-Properties

## Premises from the source
Brezis 2011, section 7.1, Proposition 7.2 (printed pp. 182-183; read from the text). H is a Hilbert space (chapter 7 convention) and A a maximal monotone operator, J_lambda = (I + lambda A)^{-1} and A_lambda = (1/lambda)(I - J_lambda) for lambda > 0. Then: (a1) A_lambda v = A(J_lambda v) for all v in H, lambda > 0; (a2) A_lambda v = J_lambda(A v) for v in D(A); (b) abs(A_lambda v) <= abs(A v) for v in D(A); (c) lim_{lambda -> 0} J_lambda v = v for all v in H; (d) lim A_lambda v = A v for v in D(A); (e) (A_lambda v, v) >= 0 for all v in H; (f) abs(A_lambda v) <= (1/lambda) abs(v) for all v in H, lambda > 0.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| H real Hilbert space (inner product space, CompleteSpace) | source | Hilbert space of chapter 7 |
| A : partial linear map with IsMaximalMonotoneLinear A | source | A maximal monotone |
| lambda > 0 in items (1), (2), (3), (6), (7); limits along nhdsWithin 0 (Ioi 0) in (4), (5) | source | Brezis' lambda > 0 and lambda -> 0 (from above) |
| v in H, resp. v in D(A) | source | as in the proposition |

## Note against source and Lean
The seven items of the Lean conjunction are exactly (a1), (a2), (b), (c), (d), (e), (f). Item 1 in Lean: for all v and lam > 0 there is a proof that J_lam v is in the domain with yosidaApprox A lam v = A (J_lam v); item 2: yosidaApprox A lam v = J_lam (A v) for v in the domain; item 3: norm bound; items 4 and 5: Tendsto along nhdsWithin 0 (Ioi 0) (the right-hand limit lambda -> 0+, which is Brezis' lambda -> 0 with lambda > 0); item 6: 0 <= inner (A_lam v) v; item 7: norm (A_lam v) <= 1/lam * norm v. Junk values: monotoneResolvent is the genuine resolvent for lam > 0 (maximal monotone on a complete space gives the bounded two-sided inverse, Proposition 7.1(c)); the only junk branches of monotoneResolvent and yosidaApprox are lam <= 0 or no inverse, which the statement never uses (all pointwise clauses require 0 < lam and the filter along (0, infinity) never evaluates at 0). yosidaApprox A lam = lam^{-1} * (id - monotoneResolvent A lam), as Brezis. Since the Statement itself says lambda > 0 throughout, it is not true only by a Lean convention. Constants: none. The statement is the full Proposition 7.2.

Verdict: PASS
