# Fidelity comparison: Convex-NonnegCone

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

No printed source is claimed; project lemma under plan.md section 7. On any measure space, the set of real Lp equivalence classes nonnegative almost everywhere is convex: for all two classes in the set and nonnegative real coefficients summing to one, their combination belongs. This uses no finite-measure or finite-exponent premise.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| α | typing | Underlying type. |
| MeasurableSpace α | ruled | Project-lemma setting; plan.md section 7 and general measures in section 14. |
| μ | ruled | Arbitrary measure; plan.md sections 7 and 14; proof below does not require sigma-finiteness.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| p | ruled | Project-lemma exponent; plan.md section 7.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| f in the cone carrier | ruled | Owner decision in plan.md section 7, 22 November 2026: project lemma with independent proof in this comparison. Every Lᵖ equivalence class. |
| x in AE order | ruled | Owner decision in plan.md section 7, 22 November 2026: project lemma with independent proof in this comparison. Almost every point. |

## Comparison and checks

Verdict: PASS

The note explicitly identifies an unprinted project lemma. The production declaration and its independent challenge have the same binders and conclusion (including production file-level α, measurable-space and μ binders). No project-defined structure appears. AE order is independent of the chosen representatives. The zero class is a witness, and on a Dirac probability space the constant one is a nonzero witness. There are no integrals, derivatives, divisions or arbitrary choices in the conclusion. No constants or existential witnesses have restricted dependencies. The target is exactly the advertised cone property. The read-only `python3 tools/mfg.py coherence` run reported no warning or failure for this note (995 notes; three unrelated problems overall).

Independent proof: intersect the full-measure sets where f and g are nonnegative and where the representative of af+bg equals the pointwise linear combination. For a,b ≥ 0 the combination is nonnegative. This works for every p including 0 and ∞; p=0 is not treated as a normed space, and its all-measurable-class convention is explicitly disclosed in Fidelity. The convexity conclusion quantifies over both elements and both coefficients, with nonnegativity and a+b=1, all defining the usual convexity predicate.
