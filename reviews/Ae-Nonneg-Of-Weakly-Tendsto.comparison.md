# Fidelity comparison: Ae-Nonneg-Of-Weakly-Tendsto

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

No printed source is claimed (empty source metadata); this is a project lemma under plan.md section 7. Independently reconstructed intended assertion: for any real Lp space with 1 ≤ p ≤ ∞, any sequence of nonnegative classes converging weakly has nonnegative limit. Weak convergence quantifies over every continuous linear functional; nonnegativity is almost everywhere. No sigma-finiteness should be needed, since a norm-closed convex cone is weakly closed.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| α | typing | Underlying type. |
| MeasurableSpace α | ruled | Project-lemma setting; plan.md section 7 and general measures in section 14. |
| μ | ruled | Arbitrary measure; plan.md sections 7 and 14; proof below does not require sigma-finiteness.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| p | ruled | Project-lemma exponent; plan.md section 7.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| Fact (1 ≤ p) | ruled | Plan.md section 7: explicitly a norm-topology statement; includes ∞.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| f : ℕ → Lp ℝ p μ | ruled | Project lemma under plan.md section 7; explicit in the note.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hf : ∀ n, 0 ≤ᵐ f n | ruled | Project lemma under plan.md section 7; explicit in the note.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| f₀ : Lp ℝ p μ | ruled | Project lemma under plan.md section 7; explicit in the note.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| hweak : ∀ φ in the continuous dual, φ(f n) → φ(f₀) | ruled | Project lemma under plan.md section 7; explicit in the note.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| n | ruled | Owner decision in plan.md section 7, 22 November 2026: project lemma with independent proof in this comparison. Every sequence index. |
| φ | ruled | Owner decision in plan.md section 7, 22 November 2026: project lemma with independent proof in this comparison. Every continuous real linear functional, after fixing the sequence and limit. |
| x in AE nonnegativity | ruled | Owner decision in plan.md section 7, 22 November 2026: project lemma with independent proof in this comparison. Almost every point of the measure space. |

## Comparison and checks

Verdict: PASS

The note explicitly identifies an unprinted project lemma. The production declaration and its independent challenge have the same binders and conclusion (including production file-level α, measurable-space and μ binders). No project-defined structure appears. AE order is independent of the chosen representatives. The zero class is a witness, and on a Dirac probability space the constant one is a nonzero witness. There are no integrals, derivatives, divisions or arbitrary choices in the conclusion. No constants or existential witnesses have restricted dependencies. The target is exactly the advertised cone property. The read-only `python3 tools/mfg.py coherence` run reported no warning or failure for this note (995 notes; three unrelated problems overall).

Independent proof: the cone is convex by pointwise order and norm closed by continuity of negative part. Hahn–Banach separation makes every closed convex subset of a real normed space weakly closed. Thus its weak limit lies in it. This holds for arbitrary measures and p=∞ and does not replace weak convergence by testing only L1 densities. The n and φ quantifiers in hf and hweak have their usual universal scope; no uniformity over φ is asserted.
