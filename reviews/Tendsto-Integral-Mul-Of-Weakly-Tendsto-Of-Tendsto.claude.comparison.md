# Fidelity audit (claude, claude-audit-2): Tendsto-Integral-Mul-Of-Weakly-Tendsto-Of-Tendsto

## Premises (from the source, before the Lean)

No source: the note carries the project-lemma tag and its Fidelity section says "No source prints this result; it is a project lemma". It is therefore compared against standard mathematics. Standard facts: for Holder conjugate p, q in [1, infinity] on any measure space, f in L^p and g in L^q give an integrable product, |integral of f g| at most ||f||_p ||g||_q, and g to (f maps to integral of f g) is a continuous linear map from L^q into the (strong) dual of L^p (an isometric embedding when p is finite or the measure is sigma-finite, in general a contraction). L^p, 1 at most p at most infinity, is a Banach space, so the uniform boundedness principle applies. Weak convergence in L^p means convergence against every continuous linear functional on L^p, i.e. the weak topology of the Banach space (for p = infinity that is the dual of L^infinity, not L^1).

## Proof sketch (own)

Let phi_g denote f maps to integral of f g, a continuous functional on L^p of norm at most ||g||_q. Weak convergence of f_n to f_0 gives phi(f_n) tends to phi(f_0) for every phi in the dual, in particular for each phi_g; by the uniform boundedness principle (L^p complete, and for each phi the sequence phi(f_n) is bounded) the norms ||f_n||_p are bounded by some M. Then |integral of f_n g_n - integral of f_0 g_0| is at most |phi_{g_n}(f_n) - phi_{g_0}(f_n)| + |phi_{g_0}(f_n - f_0)| at most ||g_n - g_0||_q M + |phi_{g_0}(f_n) - phi_{g_0}(f_0)|, and both terms tend to 0. This works for all pairs of conjugate exponents including (1, infinity) and (infinity, 1), because weak convergence is tested against all functionals of L^p, in particular those given by L^q. So the statement is true as written, on every measure space (no sigma-finiteness needed since only the Holder pairing and the Banach space structure are used).

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| alpha measurable space and mu a measure (no sigma-finiteness) | standing | Hypothesis-free setting of Holder's inequality; the sketch needs nothing more |
| p, q in [1, infinity] Holder conjugate (1/p + 1/q = 1, 1/infinity = 0), Fact 1 at most p and 1 at most q | standing | Standard conjugate exponents; the Facts supply the normed-space structure on L^p and L^q |
| f_n in L^p, f_0 in L^p, with phi(f_n) tending to phi(f_0) for every phi in the strong dual of L^p | standing | Definition of weak convergence in a Banach space (all functionals, which for p = infinity is the genuine weak topology of L^infinity) |
| g_n, g_0 in L^q with g_n tending to g_0 in norm | standing | Strong convergence in L^q |

## Theorem verdicts

Conclusion: the integral of f_n g_n tends to the integral of f_0 g_0 (Lean integral of the pointwise product of representatives). Each product is integrable by Holder, so these are genuine Bochner integrals and the value does not depend on the representatives chosen; there is no junk. Real-valued L^p (the note says real). Constants and witnesses: none. Vacuity: constant sequences satisfy the hypotheses; the hypotheses are not contradictory for nonreflexive spaces either (strongly convergent sequences are weakly convergent). No definitions or argument-free Prop; the statement equals the challenge in Challenges.AnalysisBase.Lp.NonnegCone.

Verdict: PASS
