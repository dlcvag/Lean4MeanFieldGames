# Fidelity audit (claude): Stampacchia-Complex-Hermitian-Minimization

## Premises from the source
Brezis 2011, section 11.4, Proposition 11.28 (printed p. 365; read from the text). H is a complex Hilbert space; a : H x H -> C satisfies (13) linear in u and (conjugate-)linear in v, (14) continuous: abs a(u,v) <= C norm u norm v, (15) coercive: Re a(u,u) >= alpha norm u^2 for some alpha > 0. K is a nonempty closed convex set, phi in H* (complex dual). Then there is a unique u in K with Re a(u, v - u) >= Re phi(v - u) for all v in K; moreover, if a(v,w) = conj a(w,v), then u is characterized by u in K and (1/2) a(u,u) - Re phi(u) = min over v in K of (1/2) a(v,v) - Re phi(v). (OCR of the text drops the conjugation bars, but the sesquilinear structure is the standard one the Hermitian condition requires.)

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| H complex inner product space, complete | source | complex Hilbert space |
| a : H ->L[C] (H ->L-star[C] C), a continuous sesquilinear form | source | (13) and (14): continuity of a as a bilinear/sesquilinear form is exactly boundedness in both variables |
| alpha > 0 with alpha norm u^2 <= Re a(u,u) | source | (15) |
| hsym : a v w = conj (a w v) | source | the Hermitian hypothesis of the "moreover" part |
| K nonempty, closed, convex over R | source | K nonempty closed convex set (convexity as a subset of the real vector space underlying H) |
| phi : strong dual of H over C | source | phi in H* |

## Note against source
Statement part 2 is the variational-inequality characterization stated for every u in H: (u in K and Re phi(v - u) <= Re a(u, v - u) for all v in K) iff (u in K attains the infimum); together with part 1 (existence and uniqueness of a minimizer) this contains the source's "moreover" (existence and uniqueness of the VI solution is the first half of Proposition 11.28, and the characterization of that solution as the minimizer is its second half; the note proves both claims for the Hermitian case, and its minimizer existence implies the VI existence). The Lean numbers are real: under hsym, a(u,u) is real (a(u,u) = conj a(u,u)), so 1/2 * (a u u).re is the source's (1/2) a(u,u). The infimum is the real infimum over the subtype K of a function bounded below by (alpha/2) norm v^2 - norm phi norm v >= -norm phi^2/(2 alpha) on a nonempty set, so it is the genuine infimum, attained (not a junk iInf value of 0 for an unbounded-below or empty family).

Own check of the mathematics: J(v) = (1/2) b(v,v) - Re phi(v) with b = Re a symmetric (by hsym: Re a(v,w) = Re conj a(w,v) = Re a(w,v)), bilinear over R, continuous and coercive on H_R; J(v) - J(u) = [b(u, v-u) - Re phi(v-u)] + (1/2) b(v-u, v-u). If u satisfies the VI the bracket is >= 0 so J(v) >= J(u) + (alpha/2) norm(v-u)^2, so u is the unique minimizer. Conversely a minimizer u satisfies J(u + t(v-u)) >= J(u) for t in (0,1] (K convex) and the derivative at t = 0+ gives the VI. Existence follows from the coercive Stampacchia theorem in H_R (or the projection theorem for the inner product b). So both statements are true.

## Note against Lean
complex_stampacchia_iff_eq_iInf has exactly the hypotheses and the conclusion (exists-unique minimizer, and the iff for every u : H) as in the note, with inner expressions 1/2 * (a u u).re - (phi u).re. The iInf is over the subtype of K, nonempty. No division other than by the constant 2.

## Weak target
It states both the minimizer existence/uniqueness and the VI equivalence; it is the "moreover" clause in full for K nonempty closed convex. Vacuity: satisfiable (H = C, a(u,v) = u conj v).

Verdict: PASS
