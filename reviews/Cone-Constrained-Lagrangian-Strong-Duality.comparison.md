# Fidelity comparison: Cone-Constrained-Lagrangian-Strong-Duality

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Checked source: local Ekeland–Témam scan, printed pp. 63–68, Chapter III §5. Standing assumptions: (V,V*) and (Y,Y*) are real locally convex separating dual pairs; A⊆V is nonempty, closed and convex; K⊆Y is a closed convex cone containing 0, not necessarily salient. J:A→R is convex and lower semicontinuous (5.10); B:A→Y is K-convex (5.11), and q∘B is lower semicontinuous for each q in K* (5.12). The feasible set is {u∈A: −B(u)∈K}; (5.13) assumes it nonempty. Φ(u,p)=J(u) when u∈A and p−B(u)∈K, and +∞ otherwise; h(p)=inf_u Φ(u,p). K* consists of continuous q nonnegative on K. The source uses negative dual variables in III.5 and explicitly allows replacing them by q=−p*≥0 (p. 68 footnote). Also checked VI.4.2, p. 184: with L(u,q)=J(u)+q(B(u)), inf_A sup_K* L equals max_K* inf_A L. This includes an attained multiplier but not a primal minimizer. The source refers to nonexistent III.5.3; its proof and Slater lemma refer to the preceding cone hypotheses, finite primal infimum and Slater.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| V | typing | Primal carrier. |
| Y | typing | Perturbation carrier. |
| NormedAddCommGroup V | ruled | Disclosed normed-space restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedSpace ℝ V | ruled | Disclosed normed-space restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedAddCommGroup Y | ruled | Disclosed normed-space restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedSpace ℝ Y | ruled | Disclosed normed-space restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| A | source | III.5 standing cone assumptions and VI.4.2. |
| C | source | III.5 standing cone assumptions and VI.4.2. |
| J | source | III.5 standing cone assumptions and VI.4.2. |
| B | source | III.5 standing cone assumptions and VI.4.2. |
| hA_ne | source | III.5 standing cone assumptions and VI.4.2. |
| hA_closed | source | III.5 standing cone assumptions and VI.4.2. |
| hA_conv | source | III.5 standing cone assumptions and VI.4.2. |
| hC_ne | source | III.5 standing cone assumptions and VI.4.2. |
| hC_closed | source | III.5 standing cone assumptions and VI.4.2. |
| hC_conv | source | III.5 standing cone assumptions and VI.4.2. |
| hC_cone | source | III.5 standing cone assumptions and VI.4.2. |
| hJ_conv | source | III.5 standing cone assumptions and VI.4.2. |
| hJ_lsc | source | III.5 standing cone assumptions and VI.4.2. |
| hB_conv | source | III.5 standing cone assumptions and VI.4.2. |
| hB_lsc | source | III.5 standing cone assumptions and VI.4.2. |
| hSlater | source | III.5 standing cone assumptions and VI.4.2. |
| u in hB_conv | source | Universal convex-combination condition (5.11). |
| u∈A in hB_conv | source | Universal convex-combination condition (5.11). |
| v in hB_conv | source | Universal convex-combination condition (5.11). |
| v∈A in hB_conv | source | Universal convex-combination condition (5.11). |
| a in hB_conv | source | Universal convex-combination condition (5.11). |
| b in hB_conv | source | Universal convex-combination condition (5.11). |
| 0≤a | source | Universal convex-combination condition (5.11). |
| 0≤b | source | Universal convex-combination condition (5.11). |
| a+b=1 | source | Universal convex-combination condition (5.11). |
| y in hC_cone | source | Cone and dual definitions, Slater, universal optimizations and attained multiplier. |
| y∈C | source | Cone and dual definitions, Slater, universal optimizations and attained multiplier. |
| t in hC_cone | source | Cone and dual definitions, Slater, universal optimizations and attained multiplier. |
| 0≤t | source | Cone and dual definitions, Slater, universal optimizations and attained multiplier. |
| pStar in hB_lsc | source | Cone and dual definitions, Slater, universal optimizations and attained multiplier. |
| positivity on C in hB_lsc | source | Cone and dual definitions, Slater, universal optimizations and attained multiplier. |
| u₀ in hSlater | source | Cone and dual definitions, Slater, universal optimizations and attained multiplier. |
| u₀∈A | source | Cone and dual definitions, Slater, universal optimizations and attained multiplier. |
| −B(u₀)∈interior C | source | Cone and dual definitions, Slater, universal optimizations and attained multiplier. |
| CStar (let) | source | Cone and dual definitions, Slater, universal optimizations and attained multiplier. |
| L (let) | source | Cone and dual definitions, Slater, universal optimizations and attained multiplier. |
| u in each infimum | source | Cone and dual definitions, Slater, universal optimizations and attained multiplier. |
| pStar in each supremum | source | Cone and dual definitions, Slater, universal optimizations and attained multiplier. |
| pBar | source | Cone and dual definitions, Slater, universal optimizations and attained multiplier. |
| pBar∈CStar | source | Cone and dual definitions, Slater, universal optimizations and attained multiplier. |

## Comparison and checks

Verdict: PASS

Note, production and independent challenge agree, and Fidelity discloses the normed restriction (plan.md section 7). The omission of a finite lower primal value is a true generalization under plan.md section 14: Slater makes the primal at most J(u₀)<∞. If it is −∞, weak duality gives every dual value ≤−∞, so q=0 attains the supremum −∞. Otherwise the finite-value Slater argument supplies a multiplier. For each feasible u, sup_{q∈C*}(J(u)+q(B(u)))=J(u); for an infeasible u, cone separation gives a positive q(B(u)) that can be scaled to infinity. These give the first equality and then strong duality. No primal attainment is claimed. Definitions CStar and L are explicit in the statement and have no hidden fields; the dual sign matches the source p. 68 footnote and VI.4.18. EReal extrema correctly retain −∞ and infeasibility values, with no real sInf fallback. A=ℝ,C=[0,∞),B=−1,J=0 is a finite-value example; J(u)=u gives the allowed unbounded-below case. The one multiplier depends on the problem and serves all u. Coherence printed no warning or failure for this note.
