# Fidelity audit (claude): Monotone-Resolvent

## Premises from the source
Brezis 2011, Section 7.1, Definition (p. 182). H a Hilbert space, A maximal monotone (so I + lambda A : D(A) -> H is bijective for every lambda > 0 by Proposition 7.1(c) and the inverse is a contraction). For lambda > 0, J_lambda = (I + lambda A)^{-1} : H -> H, a bounded linear operator with J_lambda f in D(A) and J_lambda f + lambda A J_lambda f = f.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| H real normed inner product space | ruled | section 14 generalization of Hilbert space: the definition only uses linear and topological structure; on a Hilbert space with A maximal monotone it is Brezis' J_lambda; elsewhere it is the junk value 0 stated in the note |
| A : linear partial map on H | source | unbounded linear operator A : D(A) -> H |
| lam : R | source | lambda; only lambda > 0 is meaningful, as in the source; the note and the docstring state that other values give 0 |
| condition 0 < lam inside the definition | source | Brezis defines J_lambda for lambda > 0 |
| existence of a continuous linear J with J(u + lam A u) = u on D(A) and for every f some u in D(A) with J f = u and u + lam A u = f | source | J is a bounded two-sided inverse of I + lam A, which is Brezis' (I + lam A)^{-1} when it exists |

## Note against Lean and junk value
Lean: monotoneResolvent A lam := if h : 0 < lam and exists J (two-sided inverse conditions) then h.2.choose else 0. Uniqueness: if J1, J2 both satisfy the conditions then for f pick u with J1 f = u and u + lam A u = f; then J2 f = J2(u + lam A u) = u = J1 f, so J1 = J2; hence the Classical.choose is not an arbitrary choice. The junk value 0 is outside the meaningful regime (lam <= 0, or no bounded inverse), is stated plainly in the Statement and docstring (the Statement says "otherwise J_lambda = 0"), and is not silently used: the note says all theorems assume 0 < lam and maximal monotonicity (and completeness of H where the existence is proved). The Statement is read as stated mathematics, including that convention, so it is not true only by an unstated Lean convention. For the resolvent of a maximal monotone operator on a Hilbert space the existence branch always holds, so on the source's domain the value is Brezis' J_lambda.

## Definition verdicts
Body: correct. Carrier: continuous linear maps H -> H, matching "bounded linear operator". Representatives: none. Characterizes the source: yes on the source's domain (it is the unique bounded two-sided inverse). Arbitrary choice: only the uniqueness-backed choice and the declared 0 junk.

Verdict: PASS
