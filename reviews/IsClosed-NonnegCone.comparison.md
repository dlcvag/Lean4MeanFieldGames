# Fidelity comparison: IsClosed-NonnegCone

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

No printed source is claimed; project lemma under plan.md section 7. For an arbitrary measure and 1 ≤ p ≤ ∞ the real positive cone in Lp is norm closed. Reconstruct independently by continuity of negative part, whose Lp norm is at most the distance to any nonnegative class. No dual representation or sigma-finiteness enters.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| α | typing | Underlying type. |
| MeasurableSpace α | ruled | Project-lemma setting; plan.md section 7 and general measures in section 14. |
| μ | ruled | Arbitrary measure; plan.md sections 7 and 14; proof below does not require sigma-finiteness.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| p | ruled | Project-lemma exponent; plan.md section 7.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| Fact (1 ≤ p) | ruled | Plan.md section 7: explicitly a norm-topology statement; includes ∞.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| f in the cone carrier | ruled | Owner decision in plan.md section 7, 22 November 2026: project lemma with independent proof in this comparison. Every Lᵖ equivalence class. |
| x in AE order | ruled | Owner decision in plan.md section 7, 22 November 2026: project lemma with independent proof in this comparison. Almost every point. |

## Comparison and checks

Verdict: PASS

The note explicitly identifies an unprinted project lemma. The production declaration and its independent challenge have the same binders and conclusion (including production file-level α, measurable-space and μ binders). No project-defined structure appears. AE order is independent of the chosen representatives. The zero class is a witness, and on a Dirac probability space the constant one is a nonzero witness. There are no integrals, derivatives, divisions or arbitrary choices in the conclusion. No constants or existential witnesses have restricted dependencies. The target is exactly the advertised cone property. The read-only `python3 tools/mfg.py coherence` run reported no warning or failure for this note (995 notes; three unrelated problems overall).

Independent proof: the negative-part map is 1-Lipschitz in Lp for p ≥ 1, including the essential-supremum norm. Its zero set is precisely the nonnegative cone. Equivalently use the closed order interval [0,∞) in the Banach lattice Lp. This supplies the general-measure proof required by plan.md section 14 and does not use a false L∞ dual-density identification.
