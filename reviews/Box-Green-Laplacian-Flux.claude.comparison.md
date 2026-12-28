# Claude audit of Box-Green-Laplacian-Flux

## Premises (source first)
Evans App. C.2 Thm 3(i): int_U Delta u dx = int_{dU} du/dnu dS for u in C^2(closure U). Box analogue: Q = prod [a_i,b_i], a <= b, u C^2 up to the boundary; flux through faces is upper minus lower integral of partial_i u. d = n+1 >= 1, degenerate boxes allowed.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| n : N | standing |  |
| a b, hle : a <= b | source |  |
| u : (Fin (n+1) -> R) -> R | source |  |
| hu : forall x in Icc a b, ContDiffAt R 2 u x | standing | C^2 of the closed box as ambient C^2 near it; same box convention as Box-Gauss-Green |

## Source against note / Lean
Statement: int_Q sum_i d_i(d_i u) = sum_i (int_{Q_i} d_i u at b_i - int_{Q_i} d_i u at a_i). Apply the box divergence theorem to F_i = d_i u, which is C^1 near Q since u is C^2 near Q. Laplacian written as sum of fderiv of (fun y => fderiv u y e_i) applied to e_i, which are genuine second derivatives. Matches. The source's v is unused in Thm 3(i), omitted correctly.

## Vacuity / junk
Derivatives genuine (regularity at every box point), integrands continuous on compact sets, integrable. No junk fallbacks. Satisfiable.

## Weak targets
Full statement.

Verdict: PASS
