# Fidelity audit (claude, claude-audit-2): Stampacchia-Complex

## Premises (from the source, before the Lean)

Brezis 2011, Section 11.4, Proposition 11.28 (printed p. 365, text read). H is a Hilbert space over C; a(u,v) : H x H to C satisfies (13) linearity in u and (conjugate-)linearity in v (sesquilinear; the conjugation bars are lost in the extracted text, and coercivity Re a(u,u) at least alpha |u|^2 is incompatible with bilinearity over C, since replacing u by i u flips the sign of a(u,u)), (14) continuity |a(u,v)| at most C |u||v|, (15) coercivity Re a(u,u) at least alpha |u|^2 with alpha greater than 0. Statement: for K a nonempty closed convex set in H and phi in H* there exists a unique u in K such that (16) Re a(u, v-u) is at least Re of the pairing of phi with v - u, for all v in K. (Convex in the book's sense is the usual real convexity, since H_R is the underlying real Hilbert space.) Proof route: apply the real Stampacchia theorem (Theorem 5.6) to H_R with inner product Re of the scalar product.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| H complex inner product space, complete | source | H a Hilbert space over C |
| a : H to H sesquilinear continuous (bundled as H toL[C] H toL-star[C] C) | source | Conditions (13) and (14) |
| alpha positive with alpha norm(u)^2 at most Re a(u,u) | source | Coercivity (15) |
| K nonempty, closed, convex over R | source | K a nonempty closed convex set in H |
| phi in StrongDual C H | source | phi in H* (continuous complex-linear functional) |
| conclusion: unique u in K with Re phi(v - u) at most Re a(u, v - u) for all v in K | source | (16); the pairing of phi with v - u is phi (v - u) |

## Theorem verdicts

The Lean statement states exactly (16) with existence and uniqueness (ExistsUnique). Sesquilinearity is bundled in the type (complex-linear in the first argument, conjugate-linear in the second), as in the source. Constants and witnesses: u depends on a, K, phi and is unique. Junk values: none (no integrals, derivatives or division). Vacuity: H = C, a(u,v) = u conj(v), alpha = 1, K = {0}, phi = 0 satisfy the hypotheses (the note's example) and non-trivial K also work. The statement equals the challenge in Challenges.AnalysisBase.FunctionalAnalysis.ComplexStampacchia. It is the full existence-uniqueness statement of (16); the "moreover" Hermitian clause is a separate note.

Verdict: PASS
