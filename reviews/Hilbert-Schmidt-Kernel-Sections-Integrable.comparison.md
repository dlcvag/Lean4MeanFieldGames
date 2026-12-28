# Fidelity comparison: Hilbert-Schmidt-Kernel-Sections-Integrable

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

No printed source is claimed; project lemma under plan.md section 7. For K in L2 of a product of sigma-finite measure spaces and u in L2 of the second factor, for almost every x the product K(x,y)u(y) is integrable in y. Tonelli gives L2 sections and Cauchy–Schwarz gives integrability. The conclusion concerns the product with u, not L1 integrability of K alone on an infinite measure space.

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
| f : Lp 𝕜 2 ν | ruled | Project lemma under plan.md section 7; arbitrary square-integrable input.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |

## Comparison and checks

Verdict: PASS

The note and the production/challenge signatures agree, with the product K(x,y)f(y) inside Integrable. Independent proof: Tonelli applied to |K|² gives L2 sections for μ-almost every x; Cauchy–Schwarz with f gives L1 integrability of each such product. This proves the general-measure claim under plan.md section 14. AE changes to f preserve integrability, and AE changes to K preserve the conclusion by Fubini. The exceptional set may depend on K and f, as the quantifier order permits; no uniform exceptional set over all f is claimed. K=0 and arbitrary f satisfy the assumptions, and nonzero bounded kernels on probability spaces do as well. The conclusion explicitly excludes junk-integral reasoning. No project bundle or hidden theorem premise appears, and no witness or numerical constant is asserted. Coherence printed no warning or failure for this note.
