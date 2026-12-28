# Fidelity audit (claude): Vigier-Monotone-Self-Adjoint-Convergence

## Premises from the source
Friedman, Foundations of Modern Analysis (1982), Chapter 6, section 6.6, Corollary 6.6.3 (printed p. 223; I read the scanned page). On a Hilbert space (operators are bounded linear operators): if {A_n} is a monotone-increasing sequence of self-adjoint operators that commute with each other (A_n A_m = A_m A_n for all m, n), and B is a self-adjoint operator that commutes with each A_n and satisfies A_n <= B for all n, then there exists a self-adjoint operator A such that {A_n} converges strongly to A. (The proof: T_n = B - A_n are positive, monotone decreasing and commuting; (T_n^2 x, x) is a decreasing nonnegative sequence, hence convergent; T_n x is Cauchy; the limit is self-adjoint.)

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| H Hilbert space over K in {R, C} (RCLike K, complete inner product space) | ruled | section 14 generalization to either scalar field; sketch: the proof uses only the inner product, positivity of the operators, Cauchy-Schwarz and monotone bounded sequences of real numbers, none depends on the field |
| A : N -> H ->L[K] H, each self-adjoint | source | sequence of (bounded) self-adjoint operators |
| hmono: Monotone A in the Loewner order | source | monotone-increasing: A_m <= A_n for m <= n, where X <= Y means Y - X is positive (Mathlib: (Y - X).IsPositive, which in particular makes Y - X self-adjoint) |
| hAA: pairwise commuting | source | A_n A_m = A_m A_n |
| B bounded self-adjoint, commuting with every A_n | source | B self-adjoint commuting with each A_n |
| hAB: A_n <= B for all n | source | A_n <= B |
| conclusion: exists L self-adjoint with A_n x -> L x for every x | source | strong convergence to a self-adjoint operator, L a continuous linear map (in the type H ->L[K] H) |

## Note against source and Lean
Same theorem. Indexing from 0 versus 1 is immaterial. The self-adjointness hypotheses are stated explicitly, as in Friedman; Mathlib's order A <= B only says B - A is positive, so Lean does not get them for free, and the Lean statement is not weaker than the source. L is bounded (a continuous linear map), as the source's "operator" means. Quantifier order: L depends on the sequence and B only, x ranges over all of H after L is chosen (strong convergence, not uniform), exactly as in the source. Vacuity: satisfiable (constant sequence, B = A_0, or diagonal operators on l^2); no junk values (no division, derivative or integral). The statement is the full corollary, not a special case.

Verdict: PASS
