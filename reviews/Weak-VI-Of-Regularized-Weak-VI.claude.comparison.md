# Fidelity audit (claude, claude-audit-2): Weak-VI-Of-Regularized-Weak-VI

## Premises (from the source, before the Lean)

No source: the note carries the project-lemma tag and its Fidelity section says "No source prints this result; it is a project lemma" (it is the elementary passage to the limit in the weak formulation of Minty's variational inequality). It is compared against standard mathematics. Standard fact: if u_n converges weakly to u_0 in a real normed space X (f(u_n) tends to f(u_0) for every continuous linear functional f), then for a fixed element w of the dual, w(v - u_n) = w(v) - w(u_n) tends to w(v) - w(u_0).

## Proof (own)

Fix v in D. Since A v and B v are elements of X', weak convergence gives (A v)(v - u_n) tending to (A v)(v - u_0) and (B v)(v - u_n) tending to (B v)(v - u_0); the second sequence converges, hence is bounded, and eps_n tends to 0, so eps_n (B v)(v - u_n) tends to 0. By the hypothesis (A v + eps_n B v)(v - u_n) = (A v)(v - u_n) + eps_n (B v)(v - u_n) is at least 0 for every n, so the limit (A v)(v - u_0) is at least 0 (closedness of [0,infinity)). No monotonicity, continuity, sign condition on eps_n or membership u_n in D is used. The statement is true as written.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| X real normed space, X' its continuous dual (StrongDual) | standing | Standard setting of weak convergence and variational inequalities; no completeness is needed |
| D a subset of X | standing | The set of test vectors v in the weak formulation |
| A, B : X to X' arbitrary maps (no continuity or monotonicity) | standing | Evaluated only at fixed test vectors, so no regularity is needed |
| eps_n a real sequence tending to 0 | standing | The regularization parameter |
| u_n in X, u_0 in X with f(u_n) tending to f(u_0) for all f in X' | standing | Weak convergence u_n to u_0, written by testing against all functionals |
| for every n and v in D, the pairing of (A + eps_n B) v with v - u_n is at least 0 | standing | The regularized weak variational inequalities |
| conclusion: for every v in D, the pairing of A v with v - u_0 is at least 0 | standing | The limit weak variational inequality |

## Verdicts

Constants: none. Junk values: none (the pairings are applications of continuous functionals; no integrals, derivatives or division). Vacuity: u_n = u_0 = 0 with D empty or A, B = 0. The statement equals the challenge in Challenges.AnalysisBase.Monotone.VanishingRegularization. Not a weak target: the note presents itself as the pure limit step.

Verdict: PASS
