# Fidelity audit (claude, claude-audit-2): Maximal-Monotone-Dense-Closed-Resolvent

## Premises (from the source, before the Lean)

Brezis 2011, Section 7.1, printed pp. 181-182 (text read). Throughout, H is a (real) Hilbert space. An unbounded linear operator A : D(A) in H to H is monotone if (Av,v) is at least 0 for all v in D(A) and maximal monotone if in addition R(I+A) = H. Proposition 7.1: for A maximal monotone, (a) D(A) is dense in H, (b) A is a closed operator, (c) for every lambda greater than 0, I + lambda A is bijective from D(A) onto H, its inverse is a bounded operator, and its norm in L(H) is at most 1. The resolvent is J_lambda = (I + lambda A)^{-1}. No constants; lambda is universally quantified after A.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| H real inner product space, complete | source | H is a Hilbert space (Chapter 7 convention); real scalars are Brezis' setting |
| A : H to H as a LinearPMap (domain a linear subspace) | source | Unbounded linear operator A : D(A) in H to H, no density assumed |
| hA : IsMaximalMonotoneLinear A | source | A monotone, and for every f there is u in D(A) with u + Au = f (Brezis' definition, p. 181) |
| lam real with 0 less than lam | source | lambda greater than 0 in (c) |

## Theorem verdicts

- Conclusion (a), (b): density of the domain; A.IsClosed is Mathlib's closed graph in H x H, which is what closed operator means. Matches.
- Conclusion (c): bijectivity of u to u + lam A u from D(A) onto H, and the resolvent as a two-sided inverse with norm at most 1. The note's resolvent is a continuous linear map; Lean's monotoneResolvent takes a junk value 0 when no continuous two-sided inverse exists. The theorem's statement does not rely on the junk: it asserts monotoneResolvent A lam f = u together with u + lam A u = f for each f, which forces the value to be the genuine inverse (if the junk branch were taken, it would force f = 0 for every f). The inverse is unique when it exists, so the Classical.choose is harmless. Reading Statement as mathematics: J_lambda is the inverse of I + lambda A, bounded, norm at most 1: this is exactly Proposition 7.1(c).
- Constants and witnesses: none; the bound is exactly 1 independent of lambda.

## Vacuity and junk values

Hypotheses are satisfiable (A = 0 with full domain, A = I). No fderiv or integral; the only junk value is the resolvent's 0 branch, shown above not to be used by the conclusion. Mechanical coherence: IsMaximalMonotoneLinear is a predicate with arguments, no argument-free Prop in the closure. Statement is not a weak target: all three parts of Proposition 7.1 are present.

Verdict: PASS
