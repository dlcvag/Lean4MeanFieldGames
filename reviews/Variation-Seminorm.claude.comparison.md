# Audit of Variation-Seminorm (claude)

## Premises from the source
Evans-Gariepy 2015, Def 5.1(i), p. 194: for open U, ||Df||(U) = sup{∫ f div φ : φ in C^1_c(U;R^n), |φ|<=1}, f in L^1(U) (BV needs L^1 and finite variation). The seminorm properties (subadditivity, absolute homogeneity of the sup) are not a numbered statement: they are an elementary consequence, which the note says plainly. Standing: Omega open.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| d : N | typing | dimension |
| Omega, hΩ : IsOpen Omega | standing | open-set convention of the chapter (p. 193) |
| u v : E d -> R | typing | ambient representatives |
| hu hv : LocallyIntegrableOn on Omega | standing | functions of the BV theory are L^1/L^1_loc on Omega; needed so the pairings are real integrals (otherwise Lean's junk 0 integral could break the identity) |
| c : R | source | scalar |

## Note against source
No printed statement; the note's claim is the standard seminorm property of the total variation sup. It states that it is an elementary consequence and not a numbered theorem. Proof sketch: for test field φ, local integrability plus compact support in Omega and bounded continuous divergence make ∫u div φ integrable; ∫(u+v) div φ = ∫u div φ + ∫v div φ ≤ V(u)+V(v); sup over φ gives subadditivity. For c>=0, ∫cu div φ = c∫u div φ and sup scales (0·∞=0, matching ENNReal); for c<0, replace φ by -φ, which is again a unit test field, so V(cu)=V(|c|u)... hence |c|V(u). All steps are true; the statement is true as written.

## Lean vs note
Conclusion: variation Ω (u+v) ≤ variation Ω u + variation Ω v ∧ variation Ω (c•u) = ofReal|c| * variation Ω u in ENNReal; matches. c=0: 0*top=0 in ENNReal, and V(0)=0, consistent. Variation is the approved Bounded-Variation definition (genuine C^1 tests, no fderiv junk). Pairings truncated below at 0 and the sup includes 0: consistent with the sup of max(·,0), subadditive since max(a+b,0)<=max(a,0)+max(b,0).

## Vacuity / junk
Hypotheses satisfiable (u=v=0, Omega=∅ or any open set). No junk integrals because of local integrability. Not a weak target: both properties asserted for all c.

## Mechanical warnings
None.

Verdict: PASS
