# Fidelity comparison: Cone-Strong-Duality-Coercive

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Checked source: local Ekeland–Témam scan, printed pp. 63–68, Chapter III §5. Standing assumptions: (V,V*) and (Y,Y*) are real locally convex separating dual pairs; A⊆V is nonempty, closed and convex; K⊆Y is a closed convex cone containing 0, not necessarily salient. J:A→R is convex and lower semicontinuous (5.10); B:A→Y is K-convex (5.11), and q∘B is lower semicontinuous for each q in K* (5.12). The feasible set is {u∈A: −B(u)∈K}; (5.13) assumes it nonempty. Φ(u,p)=J(u) when u∈A and p−B(u)∈K, and +∞ otherwise; h(p)=inf_u Φ(u,p). K* consists of continuous q nonnegative on K. The source uses negative dual variables in III.5 and explicitly allows replacing them by q=−p*≥0 (p. 68 footnote). Proposition III.5.2, p. 66, assumes V reflexive Banach, Slater, and J(u)→+∞ along A as ||u||→∞. It concludes both primal and dual attainment, equality of values, and complementary slackness. The printed header omits (5.12), although the proof invokes Lemma III.5.2; scalarwise lower semicontinuity is essential for primal attainment and must be disclosed as a correction.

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
| hslater | source | Slater condition (5.24). |
| u₀ in hslater | source | Slater condition (5.24). |
| u₀∈A | source | Slater condition (5.24). |
| −B(u₀)∈interior K | source | Slater condition (5.24). |
| hV | source | Reflexivity in III.5.2; onto the Banach double dual implies completeness. |
| hcoer | source | Coercivity (5.25), R may depend on M and J,A. |
| M in hcoer | source | Coercivity (5.25), R may depend on M and J,A. |
| R in hcoer | source | Coercivity (5.25), R may depend on M and J,A. |
| u in hcoer | source | Coercivity (5.25), R may depend on M and J,A. |
| u∈A in hcoer | source | Coercivity (5.25), R may depend on M and J,A. |
| R<‖u‖ | source | Coercivity (5.25), R may depend on M and J,A. |
| u_bar | source | Primal/dual attainment, equality and (5.27). |
| q_bar | source | Primal/dual attainment, equality and (5.27). |
| u in primal optimality | source | Primal/dual attainment, equality and (5.27). |
| u∈A and −B(u)∈K | source | Primal/dual attainment, equality and (5.27). |
| q in dual optimality | source | Primal/dual attainment, equality and (5.27). |
| q∈K* | source | Primal/dual attainment, equality and (5.27). |
| u in dual objective | source | Primal/dual attainment, equality and (5.27). |

## Comparison and checks

Verdict: PASS

The normed-space restriction is stated in the Statement and explicitly compared with the locally convex source in Fidelity. The production and challenge signatures agree. Mathlib PointedCone here means a convex cone containing zero, not a salient cone K∩(−K)={0}; this agrees with the source’s distinction on p. 63. No project hypothesis structure is involved. Definitions IsProper and subdifferential were unfolded: properness is no bottom values and some non-top value; a subgradient includes both finiteness conditions at the base point and a global supporting inequality. Their bodies, carriers, representative independence, characterization and absence of arbitrary-choice dependence all pass in these uses. All infima/suprema are in EReal, and every use of toReal is restricted to a finite effective domain. Coherence printed no warning or failure for this note.

The source’s III.5.2 header omits (5.12), but (5.12) is an explicit standing hypothesis on p. 64 and the proof invokes the lemma needing it. Fidelity expressly records the omission and includes hB_lsc. Without it, A=[1,∞), J(u)=u², B(1)=1 and B(u)=−1 for u>1, K=[0,∞) give a convex B and Slater point 2 but feasible set (1,∞), with unattained infimum 1. Thus the formal statement uses the mathematically necessary standing reading. This source omission is not yet in the inspected misprints list; it should be added by a separate authorized edit.

Proof sketch: convex closed scalarized constraints make the feasible set weakly closed. A nonempty coercive objective sublevel is bounded, weakly closed and weakly compact by reflexivity; lsc gives a minimizer and a finite minimum. Apply Slater stability to obtain a dual multiplier, and equality with weak duality gives complementary slackness. No reflexivity of Y is needed. All witnesses depend on the full problem, and the same witnesses satisfy every competitor inequality. A=ℝ, K=[0,∞), B=−1, J(u)=u² yields u_bar=0,q_bar=0, showing satisfiability.
