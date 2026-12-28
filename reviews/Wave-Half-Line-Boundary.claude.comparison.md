# Audit of Wave-Half-Line-Boundary (claude)

## Premises from the source (Evans, PDE, 2nd ed., Sec. 2.4.1, "A reflection method", eqs. (9)-(10), printed p. 69)
Half-line wave equation u_tt - u_xx = 0 on (0,infty) x (0,infty), u = g, u_t = h on t = 0, u = 0 on x = 0, with g in C^2, h in C^1 on [0,infty) and the compatibility conditions g(0) = h(0) = g''(0) = 0. Solution by odd reflection, formula (10): for x >= t >= 0, u = [g(x+t) + g(x-t)]/2 + (1/2) int_{x-t}^{x+t} h; for 0 <= x <= t, u = [g(x+t) - g(t-x)]/2 + (1/2) int_{t-x}^{x+t} h. The project's waveHalfLine uses the branch t <= x and else, which agrees on x = t when g(0) = 0.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| g, h : R -> R | typing | total functions; only their values on [0,infty) matter |
| hg : ContDiffOn R 2 g (Ici 0) | source | g in C^2([0,infty)) |
| hh : ContDiffOn R 1 h (Ici 0) | source | h in C^1([0,infty)) |
| hg0 : g 0 = 0, hh0 : h 0 = 0 | source | compatibility conditions |
| hg''0 : derivWithin (derivWithin g (Ici 0)) (Ici 0) 0 = 0 | source | g''(0) = 0, the third compatibility condition (one-sided second derivative); it is a source hypothesis even though this boundary statement may not use it |
| t0, ht0 : 0 <= t0 | source | boundary time, (the source states the boundary condition for t > 0; t0 = 0 is the corner) |

## Note against source
Conclusion: waveHalfLine g h 0 t0 = 0 (pointwise) and the limit as (x,t) -> (0,t0) from the open quadrant is 0. This is the boundary condition (9)_3 for the formula, pointwise and as an interior limit (the source's PDE statement is u = 0 on x = 0). Check: at x = 0 and t0 > 0 the second branch gives [g(t0) - g(t0)]/2 + (1/2) int_{t0}^{t0} h = 0; at t0 = 0 the first branch gives g(0) = 0. The interior limit follows from continuity of u on [0,infty)^2 (needs g(0) = 0 for the match along x = t), shown in Wave-Half-Line-Regularity. True as stated; the note's claims match the Lean.

## Vacuity / junk values
Hypotheses satisfiable (g = h = 0). The interval integrals are over continuous h on [0,infty) (integrable, see Wave-Half-Line-Integrable) so no integral junk; derivWithin is within the closed half line where g is C^2 (genuine). The filter nhdsWithin (0,t0) {0 < x, 0 < t} is nontrivial for t0 >= 0, so the Tendsto is not vacuous.

## Mechanical warnings
None.

Verdict: PASS
