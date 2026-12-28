# Fidelity comparison: Hilbert-Schmidt-Kernel-Conjugate-Transpose

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

No printed source is claimed; project lemma under plan.md section 7. For a square-integrable real or complex kernel on a product of sigma-finite measure spaces, swapping the variables and conjugating preserves square integrability and the L2 norm. This follows from the product-measure swap identity and the pointwise norm identity for conjugation.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| X | typing | Underlying carrier. |
| Y | typing | Underlying carrier. |
| 𝕜 | typing | Underlying carrier. |
| MeasurableSpace X | ruled | Project lemma; plan.md sections 7 and 14. Product-measure proof below uses these assumptions.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| MeasurableSpace Y | ruled | Project lemma; plan.md sections 7 and 14. Product-measure proof below uses these assumptions.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| RCLike 𝕜 | ruled | Project lemma; plan.md sections 7 and 14. Product-measure proof below uses these assumptions.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| μ : Measure X | ruled | Project lemma; plan.md sections 7 and 14. Product-measure proof below uses these assumptions.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| ν : Measure Y | ruled | Project lemma; plan.md sections 7 and 14. Product-measure proof below uses these assumptions.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| SigmaFinite μ | ruled | Project lemma; plan.md sections 7 and 14. Product-measure proof below uses these assumptions.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| SigmaFinite ν | ruled | Project lemma; plan.md sections 7 and 14. Product-measure proof below uses these assumptions.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| K : X × Y → 𝕜 | ruled | Project lemma; plan.md sections 7 and 14. Product-measure proof below uses these assumptions.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hK : MemLp K 2 (μ.prod ν) | ruled | Project lemma; plan.md sections 7 and 14. Product-measure proof below uses these assumptions.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |

## Comparison and checks

Verdict: PASS

The note and the production/challenge signatures agree. There are no project bundles. Independent proof: product-measure swap is measure preserving for sigma-finite factors; composition therefore preserves MemLp, and conjugation preserves pointwise norm and strong measurability. This proves the general measure-space assertion under plan.md section 14, for real and complex scalars alike. K=0 is admissible; on two probability spaces K=1 supplies a nonzero example. The conclusion has no integral or division and no witness or constant. No finite-dimensional target assumption is silently missing: RCLike supplies the scalar field. The assertion is invariant under AE changes to K. The note slightly overstates sigma-finiteness as making product measures well defined; product measures can be defined more generally, but the Statement correctly assumes sigma-finiteness and the explanation does not change its mathematical claim. Coherence printed no warning or failure for this note.
