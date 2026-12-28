# Claude audit of BV-Poincare-Ball

## Premises (source first)
Evans-Gariepy Thm 5.10(ii): n >= 2, f in BV_loc(R^n), then ||f - f_B||_{L^{n/(n-1)}(B)} <= C2 ||Df||(B^0) for every ball, with C2 depending only on n. Constant is uniform in centre, radius and f.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N | source |  |
| hd : 2 <= d | source |  |
| C2 existential, 0 < C2 (before x, r, f) | source |  |
| x : E d | source |  |
| r > 0 | source |  |
| f : E d -> R | source |  |
| LocallyIntegrableOn f (ball x r) | source |  |
| variation (ball x r) f < top | source |  |

The source's f in BV_loc(R^n) is replaced by the weaker local-in-the-ball pair of hypotheses (implied by the source's), a generalization within the same theorem; it is true because the mollify-and-exhaust argument only uses finite variation and local integrability on B, and the conclusion adds integrability on B. No hypothesis is added.

## Source against note / Lean
Exponent d/(d-1) as ENNReal with d >= 2 is the usual value (d-1 >= 1, no junk division). Conclusion: IntegrableOn on the whole ball (so the average is genuine) and the norm bound with positive constant depending only on d, and variation of the open ball, as in the source. Open vs closed ball: boundary null. Right side is ofReal C2 * variation in ENNReal; if variation is finite (hypothesis) it is a genuine bound.

## Vacuity / junk
Hypotheses satisfiable (constants, indicators of subballs). Average is junk only if f not integrable, but integrability is proved in the conclusion. Variation truncation harmless (approved definition).

## Weak targets
Full Poincare-Sobolev with mean, not a lemma.

Verdict: PASS
