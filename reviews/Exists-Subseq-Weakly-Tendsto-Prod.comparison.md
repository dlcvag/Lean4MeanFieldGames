# Fidelity comparison: Exists-Subseq-Weakly-Tendsto-Prod

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

No printed source is claimed; project lemma under plan.md section 7. A bounded sequence in the product of two reflexive real Banach spaces has a common strictly increasing subsequence converging weakly in each factor. One may extract in the first factor and then in the second; composition preserves the first convergence. Reflexivity, not merely boundedness in L1, is essential.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| X | typing | Underlying carrier. |
| Y | typing | Underlying carrier. |
| NormedAddCommGroup X | ruled | Project lemma; plan.md sections 7 and 14, normed-space setting justified below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedSpace ℝ X | ruled | Project lemma; plan.md sections 7 and 14, normed-space setting justified below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedAddCommGroup Y | ruled | Project lemma; plan.md sections 7 and 14, normed-space setting justified below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedSpace ℝ Y | ruled | Project lemma; plan.md sections 7 and 14, normed-space setting justified below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hX : surjective canonical inclusion into X double dual | ruled | Project lemma; plan.md sections 7 and 14, normed-space setting justified below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hY : surjective canonical inclusion into Y double dual | ruled | Project lemma; plan.md sections 7 and 14, normed-space setting justified below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| u : ℕ → X × Y | ruled | Project lemma; plan.md sections 7 and 14, normed-space setting justified below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hu : bounded range u | ruled | Project lemma; plan.md sections 7 and 14, normed-space setting justified below.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| x | ruled | Owner decision in plan.md section 7, 22 November 2026: project lemma with independent proof in this comparison. Existential weak limit in X. |
| y | ruled | Owner decision in plan.md section 7, 22 November 2026: project lemma with independent proof in this comparison. Existential weak limit in Y. |
| φ | ruled | Owner decision in plan.md section 7, 22 November 2026: project lemma with independent proof in this comparison. One common existential subsequence map. |
| StrictMono φ | ruled | Owner decision in plan.md section 7, 22 November 2026: project lemma with independent proof in this comparison. Actual subsequence, not arbitrary reindexing. |
| fx | ruled | Owner decision in plan.md section 7, 22 November 2026: project lemma with independent proof in this comparison. Every continuous functional on X, after choosing φ. |
| fy | ruled | Owner decision in plan.md section 7, 22 November 2026: project lemma with independent proof in this comparison. Every continuous functional on Y, after choosing φ. |
| n | ruled | Owner decision in plan.md section 7, 22 November 2026: project lemma with independent proof in this comparison. Natural index in the two limits. |

## Comparison and checks

Verdict: PASS

The note, challenge WeakProduct and production declaration agree, including surjectivity rather than an unmentioned separability assumption. Independent proof: each canonical inclusion is an isometry onto a Banach double dual, hence X and Y are complete and reflexive. Extract a weakly convergent subsequence of the bounded first coordinates by Eberlein–Smulian, then one of its bounded second coordinates; compose the two strictly increasing maps. The resulting x, y and φ depend on the whole sequence and both spaces, and the same φ works for every fx and fy, exactly as in the note. A constant zero sequence in ℝ² shows satisfiability. No p=1 compactness claim, scalar-density duality, partial operation or project bundle is present. This is a full common-subsequence conclusion, not two unrelated subsequences. Coherence printed no warning or failure for this note.
