# Fidelity audit (claude): Weak-VI-Of-Regularized-Strong-VI

## Premises
No printed source (sources empty; the note carries the project-lemma tag and says plainly that no source prints it). Compared against standard mathematics (Minty's trick for variational inequalities). Setting: X real normed space with dual X', K subset X (not assumed convex or closed), A and B : X -> X' monotone on K (<A v1 - A v2, v1 - v2> >= 0 for v1, v2 in K). eps_n >= 0, eps_n -> 0; u_n in K with u_n converging weakly to u_0 (f(u_n) -> f(u_0) for every f in X'); strong regularized inequalities <(A + eps_n B) u_n, v - u_n> >= 0 for every v in K. Claim: <A v, v - u_0> >= 0 for every v in K.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| X real normed space, K any subset | standing | arbitrary subset: the argument uses only the inequalities against points of K and weak convergence (the conclusion does not claim u_0 in K, as the note says) |
| A, B : X -> StrongDual X, monotone on K | standing | Minty monotonicity, the standing property of the lemma |
| eps : N -> R with eps_n >= 0 and eps_n -> 0 | standing | nonnegative vanishing regularization parameters (the nonnegativity is used in the Minty step) |
| u : N -> X with values in K | standing | the sequence of regularized solutions |
| u_0 : X with weak convergence hweak (every strong dual functional converges) | standing | weak limit |
| hvi: for every n and v in K, 0 <= <(A + eps_n B) u_n, v - u_n> | standing | regularized strong variational inequality |
| conclusion for v in K: 0 <= <A v, v - u_0> | standing | the weak (Minty) inequality for the unregularized operator |

## Proof (own)
Fix v in K. Monotonicity of A on K (u_n, v in K): <A v - A u_n, v - u_n> >= 0, so <A v, v - u_n> >= <A u_n, v - u_n> >= -eps_n <B u_n, v - u_n> by hvi. Monotonicity of B on K: <B u_n - B v, u_n - v> >= 0, i.e. <B u_n, v - u_n> <= <B v, v - u_n>, and since eps_n >= 0: -eps_n <B u_n, v - u_n> >= -eps_n <B v, v - u_n>. Hence <A v, v - u_n> >= -eps_n <B v, v - u_n>. As n -> infinity, <A v, v - u_n> -> <A v, v - u_0> (weak convergence tested with the functional A v), while <B v, v - u_n> converges (to <B v, v - u_0>), hence is bounded, and eps_n -> 0, so the right side tends to 0. Thus <A v, v - u_0> >= 0. The statement is true. The theorem is not vacuous (e.g. constant sequences).

## Note against Lean
Lean: IsMonotoneOperator K A and K B (for v1, v2 in K, 0 <= (A v1 - A v2)(v1 - v2)), eps_n >= 0 and tends to 0, u n in K, weak convergence over StrongDual, hvi with (A + eps n * B)(u n) applied to v - u n, conclusion v in K implies 0 <= (A v)(v - u0). Pairings are applications of continuous linear functionals (no junk). Matches the note exactly.

Verdict: PASS
