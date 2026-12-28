# Fidelity comparison: Lagrangian-Perturbation-Continuity-Iff-Bounded-Superlevels

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Checked source: local Ekeland–Témam scan, Chapter VI §4.1, pp. 182–183, with standing assumptions (1.13)–(1.16) on p. 168. Two separating locally convex dual pairs V,V* and Y,Y*, A⊆V, B⊆Y*, and real-valued L on A×B. Define Φ(u,p)=+∞ outside A and sup_{p*∈B}(⟨p,p*⟩+L(u,p*)) on A. Lemma VI.4.3 under (4.10)–(4.11) equates existence of u₀ with Φ(u₀,·) finite and continuous at 0 and existence of u₀ for which every real superlevel {p*∈B:L(u₀,p*)≥ρ} is bounded. The intended u₀ is in A; otherwise the slice is +∞. The standing nonemptiness of B matters. The proof cites nonexistent Proposition I.4.3; the equivalence needs its own mathematical check, including whether completeness of the normed predual is assumed.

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
| hB_closed | source | VI.4.10–4.11; closure and usc in the separating dual-pair topology, here weak-*. |
| hB_conv | source | VI.4.10–4.11; closure and usc in the separating dual-pair topology, here weak-*. |
| hL_conc | source | VI.4.10–4.11; closure and usc in the separating dual-pair topology, here weak-*. |
| hL_usc | source | VI.4.10–4.11; closure and usc in the separating dual-pair topology, here weak-*. |
| u in hL_conc | source | VI.4.10–4.11; closure and usc in the separating dual-pair topology, here weak-*. |
| u∈A in hL_conc | source | VI.4.10–4.11; closure and usc in the separating dual-pair topology, here weak-*. |
| u in hL_usc | source | VI.4.10–4.11; closure and usc in the separating dual-pair topology, here weak-*. |
| u∈A in hL_usc | source | VI.4.10–4.11; closure and usc in the separating dual-pair topology, here weak-*. |
| hB_ne | standing | Nonempty B, VI.1.14. |
| u₀ on left | source | Finite continuity and every superlevel bounded in VI.4.13–4.14. |
| Φ(u₀,0)<⊤ | source | Finite continuity and every superlevel bounded in VI.4.13–4.14. |
| ContinuousAt Φ(u₀,·) 0 | source | Finite continuity and every superlevel bounded in VI.4.13–4.14. |
| u₀ on right | source | Finite continuity and every superlevel bounded in VI.4.13–4.14. |
| u₀∈A | source | Finite continuity and every superlevel bounded in VI.4.13–4.14. |
| ρ | source | Finite continuity and every superlevel bounded in VI.4.13–4.14. |
| pStar in superlevel | source | Finite continuity and every superlevel bounded in VI.4.13–4.14. |
| pStar∈B | source | Finite continuity and every superlevel bounded in VI.4.13–4.14. |
| ρ≤L(u₀,pStar) | source | Finite continuity and every superlevel bounded in VI.4.13–4.14. |

## Comparison and checks

Verdict: PASS

The production signature agrees with the Statement, and the normed restriction is disclosed in Fidelity under plan.md section 7. No challenge is attached. The definition lagrangianPerturbation was inspected: +∞ off A, sup_{q∈B}(q(p)+L(u,q)) on A, with the finite summands cast to EReal only after addition. Its body, carrier, representative independence, characterization and arbitrary-choice checks all PASS; classical membership decisions do not alter the function. No project hypothesis bundles are present. Coherence printed no warning or failure for this note.

The explicit finite-value guard prevents continuity of constant +∞ from masquerading as the source’s finite continuity. Nonempty B gives a finite affine lower bound and excludes −∞. Left-to-right: local upper boundedness of Φ near zero bounds q(p)+ρ for q in each superlevel and all p in a small ball, giving a uniform operator-norm bound for that superlevel. Right-to-left: choose q₀∈B. A bounded superlevel below L(u₀,q₀), together with concavity, yields linear decay of L outside a sufficiently large ball centered at q₀. Weak-* closedness and usc give a continuous affine minorant of −L, controlling L above on that ball. Thus the supremum defining Φ is bounded above on a neighborhood of zero and bounded below by a finite affine function; convexity implies finite continuity at zero. This argument uses separation and explicit norm bounds, not a Banach–Steinhaus step requiring completeness. V is only an index type, a justified generalization under plan.md section 14. The witness u₀ is existential on each side, and the bound may depend on ρ and u₀; no uniform bound over all levels is asserted. A singleton A, B={0}, L=0 witnesses both sides. The erroneous printed reference to I.4.3 is recorded in misprints row 1 and is not used as a proof.
