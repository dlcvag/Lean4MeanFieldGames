# Claude audit of Box-Poisson-Weak-Formulation

## Premises (source first)
Evans Sec 6.1.2 eq (7): for -Delta u = f classical, multiplying by a test function v vanishing on the boundary and integrating by parts gives int Du.Dv = int f v. Here: box Q, a <= b, u C^2 up to the boundary, -Delta u = f pointwise on Q, test functions phi C^1 up to the boundary with phi = 0 on the topological boundary. No boundary condition on u. The source also does density to H_0^1; not part of this classical step.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| n, a b, hle : a <= b | source |  |
| u f phi : (Fin (n+1) -> R) -> R | source |  |
| hu : ContDiffAt R 2 u at every point of Icc a b | standing | box C^k convention |
| hf : forall x in Icc a b, -Delta u x = f x | source | the equation, on the closed box by continuity |
| hphi : ContDiffAt R 1 phi on Icc a b | standing | box C^1 convention |
| hphi_bdry : phi = 0 on frontier (Icc a b) | source |  |

## Source against note / Lean
Conclusion int_Q sum_i d_i u d_i phi = int_Q f phi. Own check: Green's first identity gives int phi Delta u = (face terms phi d_i u = 0) - int grad u.grad phi, so int grad u . grad phi = -int phi Delta u = int f phi. Holds in degenerate boxes (volume zero or faces coincide). Note: Lean states it for the closed-box equation; f equals -Delta u on Q, so it is continuous there and integrable, no regularity assumption on f beyond the equation is needed. The weak-solution definition of the source is not claimed.

## Vacuity / junk
Genuine derivatives, continuous integrands on the compact box, no fallback zero. Satisfiable (u = 0, f = 0, or u = x(1-x) on [0,1]).

## Weak targets
Classical weak-formulation identity as stated in the source's motivation; it does not claim the full Dirichlet weak-solution definition, which the note says openly.

Verdict: PASS
