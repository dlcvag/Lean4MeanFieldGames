# Audit of Wave-Half-Line-Integrable (claude)

## Premises from the source (Evans, PDE, 2nd ed., Sec. 2.4.1, "A reflection method", eqs. (9)-(10), printed p. 69)
Half-line wave equation u_tt - u_xx = 0 on (0,infty) x (0,infty), u = g, u_t = h on t = 0, u = 0 on x = 0, with g in C^2, h in C^1 on [0,infty) and the compatibility conditions g(0) = h(0) = g''(0) = 0. Solution by odd reflection, formula (10): for x >= t >= 0, u = [g(x+t) + g(x-t)]/2 + (1/2) int_{x-t}^{x+t} h; for 0 <= x <= t, u = [g(x+t) - g(t-x)]/2 + (1/2) int_{t-x}^{x+t} h. The project's waveHalfLine uses the branch t <= x and else, which agrees on x = t when g(0) = 0.

Not a theorem of the source: the note describes it as an explicit formalization certificate for the integrability that Evans uses implicitly in (10); no printed statement. I treat it as a project lemma (plan.md sec. 7, ruling of 22 Nov 2026), with the proof sketch below. (Maintainer remark: the note's front matter has no project-lemma tag; I cannot edit it.)

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| h : R -> R, hh : ContinuousOn h (Ici 0) | ruled | project lemma (22 Nov paragraph); continuity of h on [0,infty) is implied by the source's h in C^1([0,infty)) (decided by the owner, plan.md section 7 / section 14) |
| x, hx : 0 <= x; t, ht : 0 <= t | ruled | project lemma; the quadrant on which formula (10) is used (decided by the owner, plan.md section 7 / section 14) |

## Proof sketch
If t <= x then x - t >= 0, so [x-t, x+t] ⊂ [0,infty); if x < t then t - x > 0 so [t-x, x+t] ⊂ [0,infty). A function continuous on [0,infty) is continuous on any compact subinterval, hence interval integrable there. True.

## Vacuity / junk values
Satisfiable (h = 0). Conclusion is two interval-integrability statements, with no junk integral; it certifies exactly that the two integrals in the definition waveHalfLine are genuine. Weak? It claims what the note says it claims (a certificate).

## Mechanical warnings
None.

Verdict: PASS
