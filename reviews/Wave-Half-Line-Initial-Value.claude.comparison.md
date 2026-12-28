# Audit of Wave-Half-Line-Initial-Value (claude)

## Premises from the source (Evans, PDE, 2nd ed., Sec. 2.4.1, "A reflection method", eqs. (9)-(10), printed p. 69)
Half-line wave equation u_tt - u_xx = 0 on (0,infty) x (0,infty), u = g, u_t = h on t = 0, u = 0 on x = 0, with g in C^2, h in C^1 on [0,infty) and the compatibility conditions g(0) = h(0) = g''(0) = 0. Solution by odd reflection, formula (10): for x >= t >= 0, u = [g(x+t) + g(x-t)]/2 + (1/2) int_{x-t}^{x+t} h; for 0 <= x <= t, u = [g(x+t) - g(t-x)]/2 + (1/2) int_{t-x}^{x+t} h. The project's waveHalfLine uses the branch t <= x and else, which agrees on x = t when g(0) = 0.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| g, h : R -> R | typing | total functions; only values on [0,infty) matter |
| hg : ContDiffOn R 2 g (Ici 0) | source | g in C^2([0,infty)) |
| hh : ContDiffOn R 1 h (Ici 0) | source | h in C^1([0,infty)) |
| hg0 : g 0 = 0, hh0 : h 0 = 0 | source | compatibility conditions |
| hg''0 : derivWithin (derivWithin g (Ici 0)) (Ici 0) 0 = 0 | source | g''(0) = 0 compatibility condition |
| x0, hx0 : 0 <= x0 | source | initial position on the half line |

## Note against source
Conclusion: waveHalfLine g h x0 0 = g x0 and the limit from the open quadrant as (x,t) -> (x0,0) is g x0. This is the initial displacement condition u = g on t = 0 of (9)_2, pointwise and as an interior limit. Check: at t = 0 <= x0 the first branch is [g(x0) + g(x0)]/2 + (1/2) int_{x0}^{x0} h = g(x0). The interior limit follows from continuity of the formula on [0,infty)^2 (g(0) = 0 makes the branches match on x = t). The initial velocity condition u_t = h is a separate claim and not asserted here; the note claims only the displacement condition, so nothing is overstated. True.

## Vacuity / junk values
Satisfiable (g = h = 0). Integrals are of a continuous function on [0,infty), integrable; no junk. The restricted neighborhood filter is nontrivial since (x0, 0) lies in the closure of the open quadrant for x0 >= 0.

## Mechanical warnings
None.

Verdict: PASS
