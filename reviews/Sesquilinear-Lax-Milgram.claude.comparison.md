# Audit of Sesquilinear-Lax-Milgram (claude)

## Premises from the source (Friedman, Foundations of Modern Analysis, Sec. 6.2, Thm 6.2.7, printed pp. 207-208)
H a Hilbert space (real or complex), B a bounded sesquilinear form on H x H (linear in the first argument, conjugate-linear in the second, |B(x,y)| <= C||x|| ||y||), with |B(x,x)| >= c ||x||^2 for some c > 0. Then every bounded linear functional f on H is f(x) = B(x,z) for a unique z in H. (I did not recover the printed theorem from the PDF text layer; the statement is the standard modulus-coercive Lax-Milgram theorem and I checked the mathematics independently.)

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| 𝕜, RCLike 𝕜 | source | R or C |
| H, NormedAddCommGroup, InnerProductSpace 𝕜 H, CompleteSpace H | source | Hilbert space |
| B : H →L[𝕜] H →L⋆[𝕜] 𝕜 | source | bounded form, linear in first, conjugate-linear in second: bundles sesquilinearity and boundedness |
| c, hc : 0 < c | source | |
| hcoer : forall x, c norm(x)^2 <= norm(B x x) | source | coercivity in modulus |
| f : StrongDual 𝕜 H | source | |

## Note against source
Conclusion ∃! z, forall x, f x = B x z: existence and uniqueness, as in the source. My proof check: by Riesz, B(x,y) = <x, Ty>-type representation with T bounded (conjugate pairing convention aside); |<Tx,x>| >= c||x||^2 gives T bounded below, and the same bound holds for T* since |<T*x,x>| = |<Tx,x>|; hence T injective with closed range and trivial range-orthogonal, so bijective; then z = T^{-1} w for the Riesz representer w of f. Unique because T injective. The statement is true.

## Vacuity / junk values
Hypotheses satisfiable (B = inner product, c = 1). No junk values: norms only, no fderiv/integral/division.

## Mechanical warnings
None.

Verdict: PASS
