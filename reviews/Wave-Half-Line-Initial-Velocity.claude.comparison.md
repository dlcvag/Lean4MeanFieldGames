# Claude audit of Wave-Half-Line-Initial-Velocity

## Premises (source first)
Evans PDE 2.4.1 eq (9)_2 (p.69): for g in C^2, h in C^1 on [0,infinity), g(0)=h(0)=0, g''(0)=0, the half-line reflection solution has u_t(x,0) = h(x) for x >= 0, as a right derivative in t at t = 0, and u_t is continuous up to the initial line.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| g h, hg, hh, hg0, hh0, hg''0 | source | same as Wave-Half-Line-Equation |
| x0 : R, hx0 : 0 <= x0 | source | x >= 0 |

## Source against note / Lean
Conclusion (1): HasDerivWithinAt (r |-> u(x0, r)) (h x0) (Ici 0) 0, the right-hand time derivative at t = 0 equals h(x0), including x0 = 0 (there u(0,r) = 0 for r >= 0 and h(0) = 0, consistent). (2): the interior time derivative deriv (r |-> u(p.1, r)) p.2 tends to h x0 as (x,t) -> (x0,0) in the open quadrant: the limit through the filter nhdsWithin (x0,0) {0<p.1, 0<p.2}, nontrivial for x0 >= 0. The interior derivatives are genuine (u is C^2 on the quadrant). Both are the printed initial velocity condition in its strongest classical form (derivative and its continuity up to the boundary). True by d'Alembert applied to the odd extensions: u_t(x,0) = h-tilde(x) = h(x) for x >= 0.

## Vacuity / junk
The filter domain is nonempty; deriv is evaluated where differentiable. Satisfiable.

Verdict: PASS
