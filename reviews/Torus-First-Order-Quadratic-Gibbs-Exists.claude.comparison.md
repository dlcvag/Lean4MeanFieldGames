# Fidelity audit (claude): Torus-First-Order-Quadratic-Gibbs-Exists

## Premises from the source
Gomes, Pimentel and Voskanyan 2016, section 2.1, eqs. (2.1)-(2.2) (printed p. 15; read from the text). The stationary first-order MFG with a drift b: abs(u_x)^2/2 + V(x) + b(x) u_x = ln m + Hbar, -(m (Du + b))_x = 0, with u, m periodic, m >= 0, integral of m = 1, integral of u = 0 (2.2), and b of zero mean. If Du + b = 0 the second equation holds; with b = psi_x (psi periodic C^infinity with zero mean) one gets u = -psi (plus a constant fixed by (2.2)), m(x) = exp(V(x) - psi_x^2/2) / (integral of exp(V - psi_x^2/2)), Hbar = ln of that integral, which solves (2.1). The source writes (2.1) in one-dimensional notation and states that the discussion passes to psi : T^d -> R.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N (any d >= 0) | ruled | section 14 generalization of the source's one-dimensional display to the d-dimensional torus (the source's own discussion is on T^d); sketch: with grad u = -grad psi the first equation reads V - abs(grad psi)^2/2 = ln m + Hbar = V - abs(grad psi)^2/2 (since ln m = -ln Z + V - abs(grad psi)^2/2 and Hbar = ln Z) and the second is the divergence of the zero vector field times m; so the identity is dimension independent |
| V, psi C^infinity on R^d, Z^d-periodic | source | smooth periodic V and psi (the source: periodic C^infinity psi) |
| psi of zero mean (source) replaced by u = -psi + (integral of psi over the cell) | source | the normalization (2.2) integral of u = 0 achieved by adding the mean; equivalent to the source's zero-mean convention for psi, and drift b = grad psi is unchanged by adding a constant to psi |
| definitions u, Z, m, Hbar | source | the explicit formulas of the source (u = -psi up to a constant, m the normalized Gibbs density, Hbar = ln Z) |
| conclusion: Z > 0, u, m smooth periodic, m > 0, integral of u = 0, integral of m = 1, the two equations pointwise | source | the solution of (2.1) with (2.2) and the normalization of m |

## Note against Lean
Lean states exactly this with euclideanCell d integrals, gradient and the trace of fderiv for the divergence. Z > 0 as an integral of a positive continuous function over a set of positive measure (Z >= exp(min) > 0), so Z^{-1} and log Z are genuine; m > 0 so log m is genuine. u, m are smooth since V, psi are, gradient psi is smooth. The first equation: 1/2 abs(grad u)^2 + inner(grad psi, grad u) + V = V - 1/2 abs(grad psi)^2 = log m + Hbar as computed. The second: m (grad u + grad psi) is the zero vector field, so the trace of its Frechet derivative is 0. Vacuity: satisfiable for any smooth periodic V, psi. The d = 0 case is harmless (the point).

Verdict: PASS
