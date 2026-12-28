# Fidelity comparison: Lagrangian-Perturbation-Convex-LSC-Right

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Checked source: local Ekeland–Témam scan, Chapter VI §4.1, pp. 182–183, with standing assumptions (1.13)–(1.16) on p. 168. Two separating locally convex dual pairs V,V* and Y,Y*, A⊆V, B⊆Y*, and real-valued L on A×B. Define Φ(u,p)=+∞ outside A and sup_{p*∈B}(⟨p,p*⟩+L(u,p*)) on A. Lemma VI.4.1 says each right slice Φ(u,·) is convex and lsc, solely as a supremum of continuous affine functions (or +∞ outside A). No convexity or continuity of L itself is needed.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| V | typing | Primal carrier. |
| Y | typing | Perturbation carrier. |
| NormedAddCommGroup Y | ruled | Disclosed normed restriction under plan.md section 7.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedSpace ℝ Y | ruled | Disclosed normed restriction under plan.md section 7.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| A | source | Sets and real Lagrangian in VI.4.1. |
| B | source | Sets and real Lagrangian in VI.4.1. |
| L | source | Sets and real Lagrangian in VI.4.1. |
| u | source | Fixed u and real epigraph in VI.4.1. |
| q=(p,r) in epigraph | source | Fixed u and real epigraph in VI.4.1. |

## Comparison and checks

Verdict: PASS

The production signature agrees with the Statement, and the normed restriction is disclosed in Fidelity under plan.md section 7. No challenge is attached. The definition lagrangianPerturbation was inspected: +∞ off A, sup_{q∈B}(q(p)+L(u,q)) on A, with the finite summands cast to EReal only after addition. Its body, carrier, representative independence, characterization and arbitrary-choice checks all PASS; classical membership decisions do not alter the function. No project hypothesis bundles are present. Coherence printed no warning or failure for this note.

Independent proof: on A the right slice is a supremum of continuous affine functions, hence convex and lsc. Off A it is constantly +∞. When B is empty the slice on A is constantly −∞, whose real epigraph is the full space and which is lsc; this verifies the disclosed extension beyond the source’s nonempty sets. V is only an indexing type; its topology and vector operations play no role, justifying their removal under plan.md section 14. The scope boilerplate says V is normed, but the Statement correctly states the stronger indexing-type version. The real epigraph avoids toReal(±∞). A singleton, B={0}, L=0 is a finite nonvacuous example. There are no witnesses or constants.
