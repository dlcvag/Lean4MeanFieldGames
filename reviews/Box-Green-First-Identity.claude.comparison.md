# Audit of Box-Green-First-Identity (claude)

## Premises from the source (Evans, PDE, 2nd ed., Appendix C.2, Theorem 3, printed p. 712)
U bounded open with C^1 boundary, u, v in C^2(U-bar), nu the outward normal. Green's first (Thm 3(ii)) identity: with the Laplacian and surface integrals over dU. The source's domain is a smooth-boundary domain, so a coordinate box (with corners) is a different, restricted, domain; face integrals with signs (b-face +, a-face -) replace the surface integral with outward normal.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| n, d = n+1 | typing | dimension, d>=1 |
| a, b, hle : a <= b | ruled | plan.md sec. 7, ruling of 22 Nov 2026 (stepping stone): a coordinate box (allowing zero side lengths) instead of the source's general C^1 domain. The title names "Box", the Statement says "coordinate-box analogue", the Fidelity says the source has a C^1-boundary domain and this is not a literal specialization, and the statement is true. Degenerate boxes: the volume integral is 0, face integrals over degenerate Q_i are 0, and the two faces of a degenerate coordinate coincide so cancel; so 0 = 0 and the formula holds. (decided by the owner, plan.md section 7 / section 14) |
| hu, hv : ContDiffAt on every point of Icc a b | ruled | same ruling: u is C^1 and v is C^2 near the box (weaker than the source's C^2 for both); regularity on a neighbourhood of the box is stronger than the source's C^k(closure) and is disclosed in the Statement; the weaker-than-source direction (u only C^1 in the first identity) is harmless (decided by the owner, plan.md section 7 / section 14) |

## Note against source
This is a restricted case (box, ambient-regular functions); the note does not claim to be the source's theorem and its Fidelity states the differences. Derivative conventions: d_i w = fderiv w x (Pi.single i 1); Laplacian = sum of d_i d_i w via fderiv of the fderiv, correct under C^2 near the box. Faces use Fin.insertNth with i.succAbove, preserving coordinate order; the two sign conventions match the outward normal on nondegenerate boxes. Integrals over Icc are over Lebesgue measure on Fin n -> R, with n = 0 giving the one-point face of measure one (endpoint evaluation), as the note says.

## Vacuity / junk values
fderiv is the genuine derivative because of ContDiffAt on all of Icc a b (so differentiable at each point of the box, and the Laplacian integrand fderiv of fderiv is genuine near the box). The integrands are continuous on compact boxes, hence integrable: no integral junk. Hypotheses satisfiable (u = v = 0, or smooth functions). Not a weak target for what it claims.

## Mechanical warnings
None.

Verdict: PASS
