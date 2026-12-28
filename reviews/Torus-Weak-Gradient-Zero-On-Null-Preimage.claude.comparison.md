# Audit of Torus-Weak-Gradient-Zero-On-Null-Preimage (claude)

## Premises from the source
Evans-Gariepy 2015, Thm 4.4(ii), (iv), printed p. 153: the C^1 chain rule and Du = 0 a.e. on {u = c}. The note says plainly that locality on the preimage of an arbitrary Lebesgue-null set is not stated there and is a strengthening proved in the project (a project lemma, plan.md sec. 7, 22 Nov 2026). The truth of the statement is the classical fact Du = 0 a.e. on u^{-1}(N) for Lebesgue null N (Marcus-Mizel type); proof sketch below.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| d : N | typing | dimension (d = 0: no coordinate) |
| p, Fact (1 <= p) (ENNReal, includes infinity) | ruled | project lemma; reduces to W^{1,1} on the finite-measure torus (decided by the owner, plan.md section 7 / section 14) |
| u : W1p d p | ruled | project lemma; element of the approved Torus-Sobolev-Space (decided by the owner, plan.md section 7 / section 14) |
| N : Set R, hN : volume N = 0 (outer measure; no measurability) | ruled | project lemma; the null set; the proof uses a measurable null superset, so no extra hypothesis needed (decided by the owner, plan.md section 7 / section 14) |
| i : Fin d | ruled | project lemma; coordinate (decided by the owner, plan.md section 7 / section 14) |

## Proof sketch (the statement is true)
N is contained in a G_delta null set B = ∩ V_m, V_m open decreasing with |V_m| -> 0. For each m, approximating 1_{V_m} by bounded continuous functions and using the C^1 chain rule on their primitives shows |∫ 1_{V_m}(u) D_i u phi| <= |V_m| ∫ |D_i phi| (weak identity). Dominated convergence gives ∫ 1_B(u) D_i u phi = 0 for all smooth periodic phi... more precisely 1_B(u) D_i u is a weak derivative of the zero function, hence zero a.e. by uniqueness of weak derivatives. Since N ⊂ B the claim follows; the statement is independent of representatives.

## Note against source
Not a restatement of Thm 4.4; the note says so and does not cite a statement the source does not make. Conclusion: ae x, value x in N -> gradient_i x = 0, for chosen representatives (invariant under null changes of representatives).

## Vacuity / junk values
Satisfiable (u = 0). The hypothesis volume N = 0 is nonvacuous (N = {0}). Not a weak target: an ae implication, which is exactly the property needed for the chain rule product. No integral junk (weak derivative classes are genuine Lp elements).

## Mechanical warnings
None.

Verdict: PASS
