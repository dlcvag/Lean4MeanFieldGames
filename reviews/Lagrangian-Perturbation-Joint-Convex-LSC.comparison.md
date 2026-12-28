# Fidelity comparison: Lagrangian-Perturbation-Joint-Convex-LSC

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Checked source: local Ekeland–Témam scan, Chapter VI §4.1, pp. 182–183, with standing assumptions (1.13)–(1.16) on p. 168. Two separating locally convex dual pairs V,V* and Y,Y*, A⊆V, B⊆Y*, and real-valued L on A×B. Define Φ(u,p)=+∞ outside A and sup_{p*∈B}(⟨p,p*⟩+L(u,p*)) on A. Lemma VI.4.2 assumes A closed convex and every L(·,p*) convex and lsc on A for p*∈B; it concludes joint convexity and lsc of Φ. The printed E in (4.4) is B, as the proof quantifies over B. The standing setting includes nonempty B; if dropping it one must check the −∞ value on A carefully.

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
| hA_closed | source | VI.4.3–4.5 and joint epigraph. |
| hA_conv | source | VI.4.3–4.5 and joint epigraph. |
| hL_conv | source | VI.4.3–4.5 and joint epigraph. |
| hL_lsc | source | VI.4.3–4.5 and joint epigraph. |
| pStar in hL_conv | source | VI.4.3–4.5 and joint epigraph. |
| pStar∈B in hL_conv | source | VI.4.3–4.5 and joint epigraph. |
| pStar in hL_lsc | source | VI.4.3–4.5 and joint epigraph. |
| pStar∈B in hL_lsc | source | VI.4.3–4.5 and joint epigraph. |
| q=((u,p),r) in epigraph | source | VI.4.3–4.5 and joint epigraph. |

## Comparison and checks

Verdict: PASS

The production signature agrees with the Statement, and the normed restriction is disclosed in Fidelity under plan.md section 7. No challenge is attached. The definition lagrangianPerturbation was inspected: +∞ off A, sup_{q∈B}(q(p)+L(u,q)) on A, with the finite summands cast to EReal only after addition. Its body, carrier, representative independence, characterization and arbitrary-choice checks all PASS; classical membership decisions do not alter the function. No project hypothesis bundles are present. Coherence printed no warning or failure for this note.

Each finite summand (u,p)↦q(p)+L(u,q) is convex and lsc on A×Y. The supremum is likewise, and extension by +∞ across the closed convex set A×Y preserves both properties. Empty B is not an overlooked counterexample: the extension is −∞ on the closed convex A×Y and +∞ off it; every finite sublevel is A×Y, and its real epigraph is (A×Y)×ℝ. Empty A gives constant +∞. These checks justify the explicitly disclosed weakening under plan.md section 14. The note records that E in printed (4.4) means B; the proof on p. 182 confirms it. This typo is absent from the inspected source misprints table and should be logged separately. A=V=ℝ, B={0}, L(u,0)=u² is a nonvacuous case. No representative, division, integral or constant-dependence issue occurs.
