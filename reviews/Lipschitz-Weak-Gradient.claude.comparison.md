# Fidelity audit (claude, claude-audit-2): Lipschitz-Weak-Gradient

## Premises (from the source, before the Lean)

Evans and Gariepy 2015 (text read): Theorem 4.5 (Section 4.2.3, p. 155): for U open and f : U to R, f is locally Lipschitz in U if and only if f is in W^{1,infinity}_loc(U); its first half is proved with test functions in C^1_c, produces weak partial derivatives g_i with sup of the difference quotients at most Lip(f restricted to W). Theorem 3.2 (Rademacher): a locally Lipschitz f : R^n to R^m is differentiable a.e. Theorem 6.5/6.6 (p. 265-266): a W^{1,p}_loc(R^n) function with n less than p at most infinity is differentiable a.e. and its derivative equals its weak derivative a.e. Evans PDE 2010, Section 5.8.2 (the scanned copy has no usable text layer; I rely on E-G, where the same facts are stated) gives the same characterization. Quantifiers: L, u are fixed, then conclusions hold a.e.; test functions are C^1 with compact support.

## Source against note

The note states globally (u L-Lipschitz on all of R^n) what the source states locally on an open set U (local version is a separate theorem in the challenge file). It assembles three source facts into one statement: Rademacher (differentiable a.e.), the identification of the a.e. gradient with the weak gradient (Theorem 6.5/6.6 route through Theorem 4.5), and the bound norm of Du at most L, which is the elementary fact that at a point of differentiability the directional derivatives of an L-Lipschitz function are at most L in modulus, hence the Euclidean norm of the gradient is at most L (take v the unit vector of Du). Every conclusion is true and appears in or follows directly from the cited sources; the citation to Theorem 4.5 (first half) alone is loose, but the Fidelity section says explicitly that the statement includes a.e. differentiability and the sharp bound, so nothing false is attributed.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| n : Nat, u on EuclideanSpace Real (Fin n) | source | R^n and f : R^n to R |
| L as nonnegative real, hu : LipschitzWith L u | ruled | Global L-Lipschitz is a restricted case of locally Lipschitz on U; the title, Statement and Fidelity name the global setting and point to the local version; plan.md section 7, Restricted statements paragraph (decided 22 November 2026) |
| i in Fin n, phi C^1 with compact support | source | Test functions C^1_c as in the source's weak-derivative definition |

## Vacuity and junk values

Hypotheses are satisfiable (any Lipschitz function). fderiv is zero off differentiability, but the first conjunct gives differentiability a.e., and the null exceptional set does not affect the integrals, the local integrability, or the a.e. norm bound; so the Statement is true as mathematics and reads the derivative as the genuine one a.e. The test-function integrands are integrable (u continuous, phi compactly supported, gradient bounded a.e. and measurable). In the weak-derivative identity the left side uses the Frechet derivative of phi in the i-th coordinate direction, which is the partial derivative (phi is C^1, so no junk). n = 0 is consistent. The constant is exactly L (no dependence on n).

## Weak target and coherence

The statement is the full forward direction of the source's equivalence (stated globally), not a lemma in disguise. The Lean statement is the challenge statement. No argument-free Prop in the closure.

Verdict: PASS
