# Claude audit of Sobolev-Bounded-Support-C1

## Premises (source first)
Evans PDE 5.6.1 Thm 3 (zero-boundary Sobolev inequality on a bounded open U, here restricted to test functions u in C_c^1(U)): 1 <= p < n, p* = np/(n-p), 1 <= q <= p*; there is C depending on n, U, p, q (through U's size) with ||u||_{L^q(U)} <= C ||Du||_{L^p(U)}. The Lean target is the C^1_c(U) case, not all of W_0^{1,p}(U) (the note says so).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| n : N | source |  |
| U : Set, hU_open | source | open set |
| hU_bdd : IsBounded U | source | bounded U |
| p q : ENNReal | source |  |
| hp : 1 <= p, hpn : p < n | source |  |
| hq : 1 <= q, hq_le : q <= n p/(n-p) | source |  |
| C, 0 < C, quantified after U, p, q and before u | source | dependence on U allowed, as in the source's "depending on n,U,p,q" |
| u : EuclideanSpace R (Fin n) -> R, ContDiff R 1 u, HasCompactSupport u | source | C^1 with compact support |
| tsupport u subset U | source | supp u compact in U |

## Source against note / Lean
Norms are over volume.restrict U, as in the source. True by GNS (Gagliardo-Nirenberg-Sobolev-C1) and Holder on the finite-measure set U with factor |U|^{1/q-1/p*}; both u and Du vanish outside tsupport u, so restricted and global norms agree. Constant C may depend on U, which is how the source states it. Positive constant is harmless. Exponent arithmetic in ENNReal has no junk (n - p > 0).

## Vacuity / junk
Empty U is fine (everything zero). fderiv genuine. Satisfiable.

## Weak targets
The C^1 compact-support case is what the declaration and note claim; the density extension to W_0^{1,p} is not claimed, so there is no hidden weakening.

Verdict: PASS
