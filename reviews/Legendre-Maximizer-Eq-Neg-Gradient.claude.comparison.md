# Audit of Legendre-Maximizer-Eq-Neg-Gradient (claude)

## Premises from the source (Gomes-Pimentel-Voskanyan 2016, Sec. 1.1.1, eqs. (1.7)-(1.8), printed p. 10)
Signed Legendre transform H(x,p,t) = sup_v [-p.v - L(x,v,t)] (1.7); where it is differentiable in p, the maximizer is v* = -D_p H (1.8). The (x,t) dependence is frozen here. (Standing: L and H are real-valued functions on R^d.)

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| d : N | typing | dimension |
| L, H : R^d -> R | source | Lagrangian and Hamiltonian, (x,t) suppressed |
| hH_le : forall q v, -<q,v> - L v <= H q | source | the "<=" half of H = sup_v (...) from (1.7), required at all q (this is what gives the global minimum of phi below) |
| p, vStar, hH_att : -<p,v*> - L v* = H p | source | v* attains the supremum at p (the "=" half of (1.7) at the point p); weaker than H(q) = sup for every q, so the theorem is stronger than the source's |
| hH_diff : DifferentiableAt R H p | source | "where H is differentiable" |

## Note against source
Conclusions: v* = -gradient H p and L(-gradient H p) = <p, gradient H p> - H p. The first is (1.8); the second follows by substituting into attainment. Proof check: phi(q) = H(q) + <q,v*> + L(v*) >= 0 by hH_le with equality at p, so p is a global minimum of a function differentiable at p; Fermat gives grad H(p) + v* = 0, hence v* = -grad H(p), and attainment gives the second identity. True. The uniqueness of the maximizer, claimed in the source's wording "its unique maximizer", follows from the conclusion (any maximizer equals -grad H(p)).

## Vacuity / junk values
Satisfiable (L = H = |.|^2/2, v* = -p). DifferentiableAt is assumed, so gradient is the genuine Frechet gradient, not the default 0. The inner product is real. No division or integral.

## Mechanical warnings
None.

Verdict: PASS
