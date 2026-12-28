# Audit of Sobolev-Interpolated-C1 (claude)

## Premises from the source (Brezis 2011, Cor. 9.10, printed p. 281)
1 <= p < N, p* = Np/(N-p): W^{1,p}(R^N) embeds continuously in L^q(R^N) for every q in [p, p*]: ||u||_q <= C ||u||_{W^{1,p}} with C = C(N,p,q); the W^{1,p} norm is ||u||_p + sum_i ||d_i u||_p (p. 263) or an equivalent norm.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| n : N | source | N; p < n forces n >= 2 |
| p, hp : 1 <= p, hpn : p < n (ENNReal, so p finite) | source | 1 <= p < N |
| q, hpq : p <= q, hq_le : q <= n p/(n-p) | source | the interpolation range p <= q <= p*; denominator n - p > 0 (also in ENNReal) |
| C > 0 chosen before u, depends only on n, p, q | source | constant C(N,p,q) |
| u : R^n -> R, ContDiff R 1 u | ruled | plan.md sec. 7, ruling of 22 Nov 2026 (stepping stone): globally C^1 instead of u in W^{1,p}; title says "C1", the Statement and Fidelity say it does not cover all Sobolev classes (decided by the owner, plan.md section 7 / section 14) |
| HasCompactSupport u | ruled | same ruling: compact support, disclosed (decided by the owner, plan.md section 7 / section 14) |

## Note against source
Restricted case of Cor. 9.10 (C^1 with compact support), named as such in the title and Statement; Fidelity says what Brezis states. The norm ||u||_p + ||Du||_p with the operator norm of the Frechet derivative equals the Euclidean gradient norm and is equivalent to the source's coordinate sum, absorbed in C. The restricted statement is true (interpolation between L^p and L^{p*} plus Gagliardo-Nirenberg-Sobolev on C^1_c, as in the proof idea). The result does not count as Cor. 9.10.

## Vacuity / junk values
Satisfiable (u = 0). u is C^1 everywhere so fderiv is the genuine derivative; eLpNorm values are finite for compactly supported C^1 functions; no integral junk.

## Mechanical warnings
None.

Verdict: PASS
