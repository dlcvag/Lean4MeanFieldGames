# Fidelity comparison: Comparable-Complete-Norms-Equivalent

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Statement or any Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and PDE* (2011), Corollary 2.8, printed p. 35 (PDF p. 50; printed 35 visible on the page, so printed = PDF − 15). Hypotheses: E is a vector space (real, as throughout the book) carrying two norms ‖·‖₁ and ‖·‖₂; E is a Banach space for each; there is a constant C ≥ 0 with ‖x‖₂ ≤ C‖x‖₁ for all x. Conclusion: the norms are equivalent, i.e. there is c > 0 with ‖x‖₁ ≤ c‖x‖₂ for all x. The orientation matters: the hypothesis bounds the second norm by the first and the conclusion bounds the first by the second. The proof applies the bounded inverse theorem (Corollary 2.7) to the identity (E, ‖·‖₁) → (E, ‖·‖₂).

## Binder and hypothesis table

Declaration: `AnalysisBase.FunctionalAnalysis.comparable_complete_norms_equivalent` (challenge `Challenges.AnalysisBase.FunctionalAnalysis.OpenMappingCorollaries`). The signature printed in the note's generated block shows `‖x‖` for both norms because of instance ambiguity; the challenge (and the Lean module, which I read) spells them `n₁.norm x` and `n₂.norm x`, and I audit that text.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | typing | Underlying type of the vector space. |
| `n₁ n₂ : NormedAddCommGroup E` | source | The two norms ‖·‖₁, ‖·‖₂ (with their additive group and metric structure). |
| `hadd : n₁.toAddCommGroup = n₂.toAddCommGroup` | typing | Lean has no "two norms on one vector space" notion; this says both norms live on the same additive group. Satisfiable by distinct norms (for example the Euclidean and sup norms on R², where it holds by `rfl`), so it is not an extra restriction. |
| `hns₁ : @NormedSpace ℝ E _ n₁.toSeminormedAddCommGroup` | standing | Real normed space for ‖·‖₁ (real scalars, as in the book); it carries the real scalar multiplication. |
| `hns₂ : @NormedSpace ℝ E _ n₂.toSeminormedAddCommGroup` | standing | Same for ‖·‖₂. |
| `hsmul : hns₁.toSMul = hns₂.toSMul` | typing | Both norms share one scalar multiplication, i.e. one vector space structure. Same justification as `hadd`. |
| `hc₁ : @CompleteSpace E n₁.toUniformSpace` | source | Banach for the first norm. |
| `hc₂ : @CompleteSpace E n₂.toUniformSpace` | source | Banach for the second norm. |
| `{C : ℝ}` | ruled | plan.md section 14 (strongest valid version): the source has C ≥ 0, the Lean lets C be any real. Proof sketch that the more general statement is true: if C < 0 and x ≠ 0 then ‖x‖₂ ≤ C‖x‖₁ < 0, impossible, so E = {0}, and the conclusion holds with c = 1; otherwise C ≥ 0 is the source hypothesis. Equivalently, the hypothesis with C implies the hypothesis with max(C, 0) because ‖x‖₁ ≥ 0. |
| `hC : ∀ x, n₂.norm x ≤ C * n₁.norm x` | source | ‖x‖₂ ≤ C‖x‖₁ for all x, correct orientation. |
| conclusion `∃ c > 0, ∀ x, n₁.norm x ≤ c * n₂.norm x` | source | Equivalence of norms; c > 0 as in the source; c is chosen before x. |

## Constants and witnesses

The witness is c, quantified before x, so it is uniform, as in the source. In Lean's proof c = ‖(id)⁻¹‖ + 1 (an operator norm plus 1, positive), the same as the book's c = 1/(the open mapping radius) in spirit.

## Traps

- Encoding of "two norms on one space": the risk is that the two instances are only propositionally linked and the statement hides an unsatisfiable or weaker setting. I checked that hadd and hsmul together force the two real vector-space structures to coincide (same addition and same scalar multiplication, and the module axioms are propositions), while leaving the norms free; they are satisfiable by two different norms on the same space, so the statement is not vacuous. The completeness hypotheses refer to each norm's own uniformity (`n₁.toUniformSpace`, `n₂.toUniformSpace`), which is the Banach condition for that norm.
- Junk values: none (norms, multiplication, no division or partial functions).
- Vacuity: satisfiable (n₁ = n₂ with hadd, hsmul, hc by `rfl`, C = 1); the conclusion is not trivial for two different complete norms.
- Restriction of the source's class: none. The source's hypotheses are all present and none is added (hadd, hsmul only transcribe "the same vector space").
- Generalization: C real instead of C ≥ 0 is the only one, justified above.
- Definitions: `NormedAddCommGroup`, `NormedSpace`, `CompleteSpace` are Mathlib's and match.
- Standalone Statement: it reads as the book does ("real vector space equipped with two norms ... sharing the same additive group structure and real scalar multiplication ... both complete"); every symbol is defined. No finding.
- Mathlib: the proof (`comparable_complete_norms_equivalent_aux`, 15 lines) is a thin wrapper over Mathlib's open-mapping consequence `LinearEquiv.toContinuousLinearEquivOfContinuous` plus the operator-norm bound, and the theorem itself transports the instances. I would not call it a one or two lemma restatement because of the instance work, but the mathematical content is Mathlib's `toContinuousLinearEquivOfContinuous` (`Analysis/Normed/Operator/Banach.lean`, line 323); a `restates_mathlib` claim naming that definition is a candidate that the author may wish to consider. Not a defect.

Verdict: PASS

All rows are source, standing, typing or ruled (C : ℝ, with the sketch above); the two-norms encoding is satisfiable and faithful, and the orientation of hypothesis and conclusion matches Corollary 2.8.
