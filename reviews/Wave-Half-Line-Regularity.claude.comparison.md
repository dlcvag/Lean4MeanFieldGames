# Claude audit of Wave-Half-Line-Regularity

## Premises (source first)
Evans PDE 2.4.1 (reflection method), formulas (9)-(10) and the closing remark p.69: for g in C^2, h in C^1 on [0,infinity) with g(0) = h(0) = 0 and the compatibility g''(0) = 0, the half-line reflection formula u(x,t) = (g(x+t)+g(x-t))/2 + (1/2) int_{x-t}^{x+t} h for x >= t >= 0 and (g(t+x)-g(t-x))/2 + (1/2) int_{t-x}^{t+x} h for 0 <= x <= t gives u in C^2 up to the boundary (the odd extensions of g and h are C^2 and C^1).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| g h : R -> R | source |  |
| hg : ContDiffOn R 2 g (Ici 0) | source |  |
| hh : ContDiffOn R 1 h (Ici 0) | source |  |
| hg0 : g 0 = 0 | source |  |
| hh0 : h 0 = 0 | source |  |
| hg''0 : derivWithin (derivWithin g (Ici 0)) (Ici 0) 0 = 0 | source | g''(0) = 0 compatibility, one-sided second derivative; genuine since Ici 0 has unique derivatives and g is C^2 on it |

## Definition used (pending separate note)
waveHalfLine uses the branch t <= x versus t > x with the same formulas as Evans (the closed side t = x: the two branches agree when g(0) = 0), so it coincides with d'Alembert's formula for the odd extensions on the quadrant. Integrals are of the C^1 function h on genuine intervals: no junk.

## Source against note / Lean
Conclusion ContDiffOn R 2 (waveHalfLine g h) (Ici 0 x Ici 0). True: odd extension of g is C^2 given g(0) = 0 and g''(0+) = 0 (and g'' odd gives continuity), odd extension of h is C^1 given h(0)=0, and d'Alembert's solution is C^2 on the plane. Hypotheses are exactly the source's.

## Vacuity
Satisfiable (g = h = 0).

Verdict: PASS
