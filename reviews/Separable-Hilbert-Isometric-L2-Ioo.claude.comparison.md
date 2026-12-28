# Claude audit of Separable-Hilbert-Isometric-L2-Ioo

## Premises (source first)
Friedman, Foundations of Modern Analysis, Cor 6.4.9: every infinite-dimensional separable Hilbert space is isometrically isomorphic to L^2(0,1) (stated over C, with the real case noted). Quantification: for every such H there exists a linear isometric isomorphism.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| K : RCLike | source | C, and R by the source's remark |
| H normed group with InnerProductSpace K H | source |  |
| CompleteSpace H | source | Hilbert space |
| SeparableSpace H | source |  |
| hH : not FiniteDimensional K H | source | infinite-dimensional |

## Source against note / Lean
Conclusion Nonempty (H linear-isometry-equiv Lp K 2 (volume.restrict (Ioo 0 1))), which is the existence statement. Linear isometric equivalence preserves the inner product by polarization, so it is an isomorphism of Hilbert spaces. Target is the genuine Mathlib Lp (a quotient by a.e. equality) on the open unit interval; Ioo versus Icc differ by a null set. Proof sketch: both sides have countably infinite Hilbert bases (L^2(0,1) is separable and infinite-dimensional), so both are isometric to l^2(N). True.

## Vacuity / junk
Hypotheses satisfiable (l^2, L^2(0,1)). Nonempty with a real Lp target is not vacuous.

## Weak targets
Full classification statement.

Verdict: PASS
