# Fidelity audit (claude): Weak-VI-On-TestSet-Of-Regularized-Weak-VI

## Premises
No printed source (sources empty; project-lemma tag, and the note says no source prints it). Compared against standard mathematics. Setting: X real normed space, K closed convex subset, D any subset (test set, independent of K), A, B : X -> X' arbitrary maps, eps_n -> 0 (any real sequence), u_n in K converging weakly to u_0, and the regularized weak (Minty-type) inequalities <(A + eps_n B) v, v - u_n> >= 0 for every n and v in D. Claim: u_0 in K and <A v, v - u_0> >= 0 for every v in D.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| X real normed space (no completeness) | standing | completeness is not used: weak closedness of closed convex sets holds in any normed space (Mazur) |
| K convex and closed | standing | needed so that K is weakly (sequentially) closed and u_0 in K |
| D any subset of X | standing | the test set on which the weak inequality holds; independent of K |
| A, B : X -> StrongDual X arbitrary, no monotonicity | standing | the argument is a direct limit passage, no monotonicity needed since the inequality is already in the weak (Minty) form |
| eps : N -> R with eps_n -> 0 (no sign) | standing | only convergence to 0 is used |
| u : N -> X with values in K, u_0 with weak convergence hweak | standing | weakly convergent sequence in K |
| hvi: for all n and v in D, 0 <= <(A + eps_n B) v, v - u_n> | standing | regularized weak variational inequality against the test set |
| conclusion: u_0 in K and for all v in D, 0 <= <A v, v - u_0> | standing | limit lies in K and satisfies the limiting weak inequality on D |

## Proof (own)
u_0 in K: a closed convex set in a normed space is weakly closed (Hahn-Banach separation), and u_n converges weakly to u_0 with u_n in K, so u_0 in K. Fix v in D: <A v, v - u_n> + eps_n <B v, v - u_n> >= 0. As n -> infinity <A v, v - u_n> -> <A v, v - u_0> and <B v, v - u_n> -> <B v, v - u_0> (weak convergence tested against A v and B v in X'), so the second term is eps_n times a bounded convergent sequence and tends to 0 whatever the sign of eps_n. Hence <A v, v - u_0> >= 0. The statement is true.

## Note against Lean
Lean: hK : Convex K, hK_closed, eps -> 0, u n in K, weak convergence, hvi over v in D with (A + eps n * B) v applied to v - u n; conclusion u0 in K and for v in D, 0 <= (A v)(v - u0). Matches the note. Pairings are values of continuous linear functionals, no junk. Vacuity: satisfiable (constant sequences, D empty or a singleton).

Verdict: PASS
