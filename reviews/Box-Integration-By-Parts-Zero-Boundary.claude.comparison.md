# Claude audit of Box-Integration-By-Parts-Zero-Boundary

## Premises (source first)
Evans App. C.2 Thm 2 eq (3): int_U u_{x_i} v dx = -int_U u v_{x_i} dx + int_{dU} u v nu^i dS. With u vanishing on the boundary the boundary term disappears. Box analogue: B = prod [a_j,b_j], u,v C^1 up to the boundary, u = 0 on the topological boundary of B, any coordinate direction i. (Roles of u and v interchanged relative to the printed formula.)

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| n, a b, hle : a <= b | source |  |
| u v : (Fin (n+1) -> R) -> R | source |  |
| hu, hv : ContDiffAt R 1 at every point of Icc a b | standing | box C^1 convention, as in Box-Gauss-Green |
| hu_bdry : forall x in frontier (Icc a b), u x = 0 | source | zero boundary condition |
| i : Fin (n+1) | source |  |

## Source against note / Lean
Conclusion int_B u d_i v = - int_B v d_i u. Own check: apply Gauss-Green to F = u v e_i: int d_i(uv) = face integrals of u v, which vanish since faces are subsets of frontier(Icc) (also when a side collapses, then the box equals its frontier and u = 0 on B). Product rule gives d_i(uv)=u d_i v + v d_i u. So the identity holds. Only u needs the boundary condition: matches the source with a boundary term u v nu^i.

## Vacuity / junk
Genuine derivatives and continuous integrands. Frontier is the actual topological boundary in the ambient space, not a trace. Hypotheses satisfiable (u = product of (x_j-a_j)(b_j-x_j)).

## Weak targets
Full identity.

Verdict: PASS
