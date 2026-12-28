# Audit of Box-Integration-By-Parts (claude)

## Premises from the source (Evans, PDE, 2nd ed., App. C.2, Thm 2, eq. (3), printed p. 712)
U bounded open with C^1 boundary, u, v in C^1(U-bar): ∫_U u_{x_i} v dx = -∫_U u v_{x_i} dx + ∫_{dU} u v nu^i dS. A coordinate box is not such a domain (corners), so this note is a restricted analogue.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| n, d = n+1 | typing | dimension >= 1 |
| a, b, hle : a <= b | ruled | plan.md sec. 7, ruling of 22 Nov 2026 (stepping stone): coordinate box instead of a general C^1 domain; title says "Box", Fidelity says it is a box analogue, not a specialization, and the statement is true. Degenerate boxes: volume terms vanish; for the degenerate coordinate i the two faces coincide and cancel; for other i the face has zero measure, so 0 = 0 (decided by the owner, plan.md section 7 / section 14) |
| hu, hv : ContDiffAt R 1 on every point of Icc a b | ruled | same ruling: C^1 on a neighbourhood of the box is stronger than C^1(U-bar), disclosed in Statement and Fidelity (decided by the owner, plan.md section 7 / section 14) |
| i : Fin (n+1) | source | the coordinate |

## Note against source
Lean's formula has u and v interchanged with respect to Evans (∫u ∂_i v = -∫ v ∂_i u + boundary); this is the same identity with roles swapped (u, v arbitrary C^1). The boundary integral of u v nu^i is upper-face minus lower-face product, the correct outward-normal sign for a box; the n=0 face is the one-point space of mass one (evaluation u v at b minus at a), matching the 1-D fundamental theorem.

## Vacuity / junk values
fderiv is a true derivative (ContDiffAt at every point of the box). Integrands are continuous on compact boxes so integrals are genuine. Satisfiable (u = v = 0, polynomials). The statement claims exactly what is proved and the note says it is a restricted analogue.

## Mechanical warnings
None (no project definitions in the signature).

Verdict: PASS
