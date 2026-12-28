# Claude audit of Touching-By-C1-Function

## Premises (source first)
Evans PDE 10.1.2 Lemma (touching by a C^1 function, p.584): u : R^n -> R continuous and differentiable at x0. Then there is v in C^1(R^n) with u(x0) = v(x0) and u - v has a strict local maximum at x0; the strict local minimum version follows by applying the lemma to -u.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| n : N | source |  |
| u : EuclideanSpace R (Fin n) -> R, hu : Continuous u | source |  |
| x0, hdu : DifferentiableAt R u x0 | source |  |

## Source against note / Lean
Both Lean declarations (touching above and below) are the two parts of the note. Above: exists v with ContDiff R 1 v, u x0 = v x0, and eventually in the punctured neighbourhood u x - v x < u x0 - v x0: strict local max of u - v. Below: reversed strict inequality: strict local min. Both are the printed claims. No extra hypothesis. The existence of the radial modulus construction in the note is the source's proof. Differentiability is a genuine DifferentiableAt hypothesis, so no fderiv junk.

## Vacuity
Satisfiable (u = 0). n = 0 trivial.

## Weak targets
Both parts are covered; the nonstrict version is not substituted.

Verdict: PASS
