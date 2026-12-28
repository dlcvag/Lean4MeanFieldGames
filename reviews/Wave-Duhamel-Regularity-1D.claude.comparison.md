# Claude audit of Wave-Duhamel-Regularity-1D

## Premises (source first)
Evans PDE 2.4.2 Thm 4(i) and Example (i), p.81 (n = 1, floor(1/2)+1 = 1): for f in C^1(R x [0,infinity)), the Duhamel function u(x,t) = (1/2) int_0^t int_{x-(t-s)}^{x+(t-s)} f(y,s) dy ds belongs to C^2(R x [0,infinity)).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| f : R -> R -> R | source |  |
| hf : ContDiffOn R 1 (p -> f p.1 p.2) (univ x Ici 0) | source | f in C^1(R x [0,infinity)), derivatives one-sided on the closed half space |

## Definition used (pending separate note)
waveDuhamel f x t = (int_0^t int_{x-(t-s)}^{x+(t-s)} f y s dy ds)/2: the printed formula. For t >= 0 only s in [0,t] enters, so only values of f on the half space matter; the integrand is continuous there, so the interval integrals are genuine (no junk), and the division by 2 is harmless.

## Source against note / Lean
Conclusion ContDiffOn R 2 (p |-> waveDuhamel f p.1 p.2) on univ x Ici 0: C^2 on the closed half space. True as in the note: u_x = (1/2) int_0^t (f(x + t - s, s) - f(x - t + s, s)) ds, u_t = (1/2) int_0^t (f(x+t-s,s) + f(x-t+s,s)) ds, both C^1 (differentiation under the integral, f in C^1), so u is C^2 including at t = 0. Hypothesis is exactly the source's n = 1 case.

## Vacuity
Satisfiable (f = 0).

Verdict: PASS
