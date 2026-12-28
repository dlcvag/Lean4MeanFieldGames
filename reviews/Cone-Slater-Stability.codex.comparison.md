# Fidelity comparison: Cone-Slater-Stability

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Checked source: local Ekeland–Témam scan, printed pp. 63–68, Chapter III §5. Standing assumptions: (V,V*) and (Y,Y*) are real locally convex separating dual pairs; A⊆V is nonempty, closed and convex; K⊆Y is a closed convex cone containing 0, not necessarily salient. J:A→R is convex and lower semicontinuous (5.10); B:A→Y is K-convex (5.11), and q∘B is lower semicontinuous for each q in K* (5.12). The feasible set is {u∈A: −B(u)∈K}; (5.13) assumes it nonempty. Φ(u,p)=J(u) when u∈A and p−B(u)∈K, and +∞ otherwise; h(p)=inf_u Φ(u,p). K* consists of continuous q nonnegative on K. The source uses negative dual variables in III.5 and explicitly allows replacing them by q=−p*≥0 (p. 68 footnote). Proposition III.5.1, p. 66, additionally assumes the primal infimum finite and a Slater point u₀∈A with −B(u₀) in interior K. It concludes stability. Definition III.2.2 and Proposition III.2.3, pp. 51–52, mean h(0) finite and a continuous subgradient at 0; the proof uses Φ(u₀,p)=J(u₀) near 0. The supporting functional may depend on the entire data.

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
| hslater | source | Slater condition (5.24). |
| u₀ in hslater | source | Slater condition (5.24). |
| u₀∈A | source | Slater condition (5.24). |
| −B(u₀)∈interior K | source | Slater condition (5.24). |
| hfin | source | Finite lower primal bound; Slater supplies a finite upper bound. |
| h (let) | source | Value function of III.2 and III.5. |
| p in h | source | Value function of III.2 and III.5. |
| u in h | source | Value function of III.2 and III.5. |
| u feasible for p | source | Value function of III.2 and III.5. |
| p in effective domain | source | Value function of III.2 and III.5. |
| supporting functional in ∂h(0) | source | Existential stability certificate, depends on A,K,J,B. |

## Comparison and checks

Verdict: PASS

The normed-space restriction is stated in the Statement and explicitly compared with the locally convex source in Fidelity. The production and challenge signatures agree. Mathlib PointedCone here means a convex cone containing zero, not a salient cone K∩(−K)={0}; this agrees with the source’s distinction on p. 63. No project hypothesis structure is involved. Definitions IsProper and subdifferential were unfolded: properness is no bottom values and some non-top value; a subgradient includes both finiteness conditions at the base point and a global supporting inequality. Their bodies, carriers, representative independence, characterization and absence of arbitrary-choice dependence all pass in these uses. All infima/suprema are in EReal, and every use of toReal is restricted to a finite effective domain. Coherence printed no warning or failure for this note.

Independent proof of the stronger, disclosed premise set: convexity of feasible mixtures gives convexity of the extended value function. Slater makes h bounded above by J(u₀) on a neighborhood of 0; h(0)>−∞ and this local upper bound exclude bottom values anywhere by convexity (mix a putative bottom point with a nearby finite point to reach 0). Thus h is proper and continuous near 0; supporting-hyperplane separation gives a continuous subgradient there. Closedness and lsc of A,K,J,B are unnecessary for this argument, as Fidelity says; section 14 permits this true generalization and the sketch establishes it. Slater gives h(0)≤J(u₀)<∞, so stability is not a bottom/top artifact. A=ℝ, K=[0,∞), B=−1, J(u)=u² gives h(0)=0 and a zero subgradient. The supporting functional is uniform over every perturbation p.
