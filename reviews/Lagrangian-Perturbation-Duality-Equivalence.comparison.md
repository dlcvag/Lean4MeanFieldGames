# Fidelity comparison: Lagrangian-Perturbation-Duality-Equivalence

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Checked source: local Ekeland–Témam scan, Chapter VI §4.1, pp. 182–183, with standing assumptions (1.13)–(1.16) on p. 168. Two separating locally convex dual pairs V,V* and Y,Y*, A⊆V, B⊆Y*, and real-valued L on A×B. Define Φ(u,p)=+∞ outside A and sup_{p*∈B}(⟨p,p*⟩+L(u,p*)) on A. Proposition VI.4.1 assumes B closed convex in the separating-duality topology and every L(u,·) concave and usc on B. It identifies the two dual problems via −Φ*(0,p*)=inf_{u∈A}L(u,p*) on B; outside B the dual objective is −∞. The primal infima also agree. Closure and usc must be weak-* when a normed predual Y is used.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| V | typing | Primal carrier. |
| Y | typing | Perturbation carrier. |
| NormedAddCommGroup V | ruled | Disclosed normed restriction under plan.md section 7.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedSpace ℝ V | ruled | Disclosed normed restriction under plan.md section 7.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedAddCommGroup Y | ruled | Disclosed normed restriction under plan.md section 7.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedSpace ℝ Y | ruled | Disclosed normed restriction under plan.md section 7.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| A | source | Sets and real Lagrangian in VI.4.1. |
| B | source | Sets and real Lagrangian in VI.4.1. |
| L | source | Sets and real Lagrangian in VI.4.1. |
| hB_closed | source | VI.4.10–4.11; closure and usc in the separating dual-pair topology, here weak-*. |
| hB_conv | source | VI.4.10–4.11; closure and usc in the separating dual-pair topology, here weak-*. |
| hL_conc | source | VI.4.10–4.11; closure and usc in the separating dual-pair topology, here weak-*. |
| hL_usc | source | VI.4.10–4.11; closure and usc in the separating dual-pair topology, here weak-*. |
| u in hL_conc | source | VI.4.10–4.11; closure and usc in the separating dual-pair topology, here weak-*. |
| u∈A in hL_conc | source | VI.4.10–4.11; closure and usc in the separating dual-pair topology, here weak-*. |
| u in hL_usc | source | VI.4.10–4.11; closure and usc in the separating dual-pair topology, here weak-*. |
| u∈A in hL_usc | source | VI.4.10–4.11; closure and usc in the separating dual-pair topology, here weak-*. |
| hA_ne | standing | Nonempty primal set, VI.1.13. |
| Φ (let) | source | Primal/dual objectives and quantifiers in VI.4.6–4.12. |
| dualObj (let) | source | Primal/dual objectives and quantifiers in VI.4.6–4.12. |
| u in infima | source | Primal/dual objectives and quantifiers in VI.4.6–4.12. |
| pStar in suprema | source | Primal/dual objectives and quantifiers in VI.4.6–4.12. |
| pStar∈B | source | Primal/dual objectives and quantifiers in VI.4.6–4.12. |
| pStar∉B | source | Primal/dual objectives and quantifiers in VI.4.6–4.12. |

## Comparison and checks

Verdict: PASS

The production signature agrees with the Statement, and the normed restriction is disclosed in Fidelity under plan.md section 7. No challenge is attached. The definition lagrangianPerturbation was inspected: +∞ off A, sup_{q∈B}(q(p)+L(u,q)) on A, with the finite summands cast to EReal only after addition. Its body, carrier, representative independence, characterization and arbitrary-choice checks all PASS; classical membership decisions do not alter the function. No project hypothesis bundles are present. Coherence printed no warning or failure for this note.

For fixed u∈A extend −L(u,·) by +∞ off weak-* closed convex B. Fenchel–Moreau in the dual pair (Y,Y*) recovers this function from its conjugate, proving the stated dual formula on B and −∞ off B. Taking the relevant infima/suprema proves the remaining clauses. The continuous dual of WeakDual is the predual evaluation space, so a norm closure substitution would be wrong; the signature correctly uses WeakDual for hB_closed and hL_usc. If B is empty, Φ is −∞ on nonempty A, its conjugate is +∞, and all dual values are −∞, as asserted. Nonempty A prevents the conflicting both-empty case. This validates the empty-B extension. No numeric constant or witness is claimed. Φ and conjugate use complete-order extrema, not real sInf junk values. A={0}, B={0}, L=0 gives a finite example.
