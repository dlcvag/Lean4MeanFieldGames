# Fidelity comparison: Cone-Perturbation-Proper-Closed-Convex

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Checked source: local Ekeland–Témam scan, printed pp. 63–68, Chapter III §5. Standing assumptions: (V,V*) and (Y,Y*) are real locally convex separating dual pairs; A⊆V is nonempty, closed and convex; K⊆Y is a closed convex cone containing 0, not necessarily salient. J:A→R is convex and lower semicontinuous (5.10); B:A→Y is K-convex (5.11), and q∘B is lower semicontinuous for each q in K* (5.12). The feasible set is {u∈A: −B(u)∈K}; (5.13) assumes it nonempty. Φ(u,p)=J(u) when u∈A and p−B(u)∈K, and +∞ otherwise; h(p)=inf_u Φ(u,p). K* consists of continuous q nonnegative on K. The source uses negative dual variables in III.5 and explicitly allows replacing them by q=−p*≥0 (p. 68 footnote). Lemma III.5.2, p. 65, asserts Φ∈Γ₀(V×Y): never −∞, finite somewhere, jointly lower semicontinuous and convex. Feasibility at p=0 is stronger than needed here: any u∈A makes Φ(u,B(u)) finite.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| V | typing | Primal carrier. |
| Y | typing | Perturbation carrier. |
| NormedAddCommGroup V | ruled | Disclosed normed-space restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedSpace ℝ V | ruled | Disclosed normed-space restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedAddCommGroup Y | ruled | Disclosed normed-space restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedSpace ℝ Y | ruled | Disclosed normed-space restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| A | source | III.5, (5.10)–(5.11); K is a convex cone containing zero. |
| hA_conv | source | III.5, (5.10)–(5.11); K is a convex cone containing zero. |
| K | source | III.5, (5.10)–(5.11); K is a convex cone containing zero. |
| J | source | III.5, (5.10)–(5.11); K is a convex cone containing zero. |
| hJ_conv | source | III.5, (5.10)–(5.11); K is a convex cone containing zero. |
| B | source | III.5, (5.10)–(5.11); K is a convex cone containing zero. |
| hB_conv | source | III.5, (5.10)–(5.11); K is a convex cone containing zero. |
| u in hB_conv | source | Universal convex-combination condition (5.11). |
| u∈A in hB_conv | source | Universal convex-combination condition (5.11). |
| v in hB_conv | source | Universal convex-combination condition (5.11). |
| v∈A in hB_conv | source | Universal convex-combination condition (5.11). |
| a in hB_conv | source | Universal convex-combination condition (5.11). |
| b in hB_conv | source | Universal convex-combination condition (5.11). |
| 0≤a | source | Universal convex-combination condition (5.11). |
| 0≤b | source | Universal convex-combination condition (5.11). |
| a+b=1 | source | Universal convex-combination condition (5.11). |
| hA_closed | source | Standing closedness and (5.10),(5.12), pp. 63–64. |
| hK_closed | source | Standing closedness and (5.10),(5.12), pp. 63–64. |
| hJ_lsc | source | Standing closedness and (5.10),(5.12), pp. 63–64. |
| hB_lsc | source | Standing closedness and (5.10),(5.12), pp. 63–64. |
| q in hB_lsc | source | Every positive continuous dual functional in (5.12). |
| q∈K* in hB_lsc | source | Every positive continuous dual functional in (5.12). |
| hA_ne | source | Standing nonempty A; feasibility (5.13) is stronger than necessary. |
| Φ (let) | source | Perturbation (5.17) and its domain. |
| w=(u,p) | source | Perturbation (5.17) and its domain. |
| w in effective domain | source | Perturbation (5.17) and its domain. |

## Comparison and checks

Verdict: PASS

The normed-space restriction is stated in the Statement and explicitly compared with the locally convex source in Fidelity. The production and challenge signatures agree. Mathlib PointedCone here means a convex cone containing zero, not a salient cone K∩(−K)={0}; this agrees with the source’s distinction on p. 63. No project hypothesis structure is involved. Definitions IsProper and subdifferential were unfolded: properness is no bottom values and some non-top value; a subgradient includes both finiteness conditions at the base point and a global supporting inequality. Their bodies, carriers, representative independence, characterization and absence of arbitrary-choice dependence all pass in these uses. All infima/suprema are in EReal, and every use of toReal is restricted to a finite effective domain. Coherence printed no warning or failure for this note.

Independent proof of the disclosed weakening: choose u₀∈A and p=B(u₀); since 0∈K, Φ(u₀,p)=J(u₀) is finite. All values are finite real or +∞, never −∞. K-convexity and convexity of J give convexity on the joint effective domain. By cone separation, the feasible pairs satisfy q(B(u))≤q(p) for every q∈K*. Each inequality is closed relative to closed A×Y by scalarwise lsc, so the feasible-pair set is closed. Intersecting it with the closed J sublevels proves lsc of Φ. This argument needs only the stated normed setting (plan.md section 14), no primal feasibility. On ℝ take A=ℝ, K=[0,∞), J(u)=u², B(u)=1: no feasible point at p=0, but the claimed perturbation theorem is substantive and valid.
