# Fidelity audit (claude): Tendsto-Integral-Mul-Of-Weakly-Tendsto

## Premises
No printed source (sources empty; the note carries the project-lemma tag and says plainly that no source prints this result). Compared against standard mathematics. On a measure space (alpha, mu), for Holder conjugate p, q in [1, infinity], g in L^q defines the bounded linear functional Lambda_g(f) = integral of f g d mu on L^p (Holder: abs(Lambda_g f) <= norm f_p norm g_q), so weak convergence of f_n to f_0 in L^p (phi(f_n) -> phi(f_0) for every continuous linear functional phi on L^p) gives Lambda_g(f_n) -> Lambda_g(f_0).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| measure space (alpha, mu) with no sigma-finiteness | standing | arbitrary measure space; the argument uses only Holder's inequality, not the identification of the dual |
| p q : ENNReal Holder conjugate (with Fact (1 <= p) and Fact (1 <= q) instances) | typing | the instances only supply the normed structure on Lp; HolderConjugate p q already implies p, q >= 1 (1/p + 1/q = 1 with 1/infinity = 0) |
| f : N -> Lp R p mu and f0 : Lp R p mu | standing | the sequence and its weak limit |
| hweak: for every phi in the strong dual of Lp R p mu, phi(f n) -> phi(f0) | standing | weak convergence in L^p, in the strongest sense (all continuous functionals, also for p = infinity) |
| g : Lp R q mu | standing | the test element in L^q |

## Proof (own)
Lambda_g : Lp R p mu -> R, f -> integral of f g is linear and bounded by Holder's inequality (the product of a representative of f and of g is integrable, with integral independent of the representatives), so Lambda_g belongs to the strong dual; apply hweak to Lambda_g. For p = infinity, q = 1 the same holds with g in L^1. The statement is true for every measure space.

## Note against Lean
Lean: Tendsto (fun n => integral of (f n) x * g x d mu) atTop (nhds (integral of f0 x * g x d mu)), where the coercions are representatives (almost everywhere functions); the integrands are integrable by Holder, so the Bochner integrals are not junk zeros, and independent of the representative. Weak target check: it is the exact statement of the note. Vacuity: satisfiable (constant sequence).

Verdict: PASS
