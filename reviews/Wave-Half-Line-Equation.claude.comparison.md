# Claude audit of Wave-Half-Line-Equation

## Premises (source first)
Evans PDE 2.4.1 eq (9)_1: the half-line reflection formula u solves u_tt - u_xx = 0 in (0,infinity) x (0,infinity), for g in C^2, h in C^1 on [0,infinity) with g(0) = h(0) = 0 and g''(0) = 0.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| g h, hg (C^2 on Ici 0), hh (C^1 on Ici 0) | source |  |
| hg0 : g 0 = 0, hh0 : h 0 = 0 | source |  |
| hg''0 : second right derivative of g at 0 is 0 | source | compatibility condition |
| x t, hx : 0 < x, ht : 0 < t | source | open quadrant |

## Source against note / Lean
Conclusion: deriv in s of (deriv in r of u(x,r)) at s = t equals deriv in y of (deriv in z of u(z,t)) at y = x: u_tt = u_xx. At an interior point u is C^2 in a neighbourhood (by Wave-Half-Line-Regularity the formula is C^2 on the closed quadrant, and an open quadrant point has a full neighbourhood inside it), so both iterated deriv terms are genuine two-sided classical second derivatives, not junk zeros. At and across the characteristic x = t the formula is C^2 thanks to the compatibility condition, which is the content of the hypotheses. True by d'Alembert applied to the odd extensions.

## Vacuity
Satisfiable (g = h = 0).

Verdict: PASS
