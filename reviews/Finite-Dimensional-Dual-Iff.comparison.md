# Fidelity comparison: Finite-Dimensional-Dual-Iff

Auditor: claude (Anthropic family), 2026-11-22.

## What changed since the earlier audit

The earlier audit passed it, recording the finrank convention as a wording finding, and it was then held. The rules of 22 November are explicit that a Statement true only by a Lean convention it does not state fails, so I re-read the printed Statement for this. It is unchanged: it still says "in all cases finrank(E') = finrank(E)" without stating the convention that finrank is 0 for infinite-dimensional spaces (the convention appears only in the Proof idea and Fidelity sections, which the book does not print). The earlier objection to the wording therefore stands, and I now count it as a failure.

## Source premises, reconstructed before reading the Lean

Source read today: Brezis (2011), Section 11.1, the paragraph after Proposition 11.2 and Proposition 11.3, printed p. 349 (PDF 364, text layer; PDF = printed + 15). If X is finite-dimensional then X' is finite-dimensional and dim X' = dim X (coordinate functionals). Proposition 11.3: X a Banach space (dim X possibly infinite) such that X' is finite-dimensional; then X is finite-dimensional and dim X = dim X'. The proof (p. 350, read earlier) uses Hahn-Banach for the canonical injection X into X''. Nothing is asserted about equality of dimensions when both spaces are infinite-dimensional.

## Statement and Lean

The Statement: E a real normed space with dual E'; E is finite-dimensional iff E' is, "and in all cases" finrank_R(E') = finrank_R(E). The Lean `finiteDimensional_dual_iff` has `(FiniteDimensional ℝ E ↔ FiniteDimensional ℝ (StrongDual ℝ E)) ∧ Module.finrank ℝ (StrongDual ℝ E) = Module.finrank ℝ E`. In Mathlib `Module.finrank` is 0 for a space that is not finite-dimensional, so for infinite-dimensional E the second conjunct reads 0 = 0 (E is infinite-dimensional iff E' is, by the first conjunct). The Lean is true.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, NormedAddCommGroup E, NormedSpace ℝ E | ruled | plan.md section 14 (The setting): a normed space for a Banach space where the argument does not use completeness. Sketch: if E' is finite-dimensional so is E''; the canonical map E into E'' is injective for every normed space by Hahn-Banach (which needs no completeness), so E is finite-dimensional; conversely if E is finite-dimensional every linear functional is continuous, so E' is the algebraic dual and has dimension dim E. |
| Conclusion: E finite-dimensional iff E' finite-dimensional | source | Both directions are in the book (the coordinate functionals and Proposition 11.3). |
| Conclusion: finrank E' = finrank E, in all cases | source | The book states dim X' = dim X when the dimension is finite. In the infinite-dimensional case the Lean equality is 0 = 0 by the Mathlib convention. See the failure below. |

## Constants and witnesses

None; the conclusion is an equivalence and an equality of dimensions.

## The mismatch

Read as mathematics, "in all cases dim E' = dim E" is false for infinite-dimensional spaces if dimension is the cardinal dimension: take E the normed space of finitely supported real sequences with the sup norm; E has countable algebraic dimension while E' = l^1 has dimension 2^aleph_0. The Statement defines finrank only by the symbol and does not say that it is 0 for infinite-dimensional spaces, so a reader who takes it as dimension is told something false. The Lean is true only by the Mathlib convention. This is exactly the case the ruling lists (a dimension that is 0 for an infinite-dimensional space): the Statement must state the convention or restrict the equality.

## Traps

- Junk values: the finrank 0 convention just discussed is the only one; no integrals, divisions or suprema appear.
- Vacuity: none; R^n is an instance and the finite case has content.
- Mathlib restatement: no; the proof combines `Subspace.dual_finrank_eq`, the double-dual injection and `FiniteDimensional.of_injective`, not one Mathlib theorem. No restates_mathlib field is needed.
- Fidelity section: citation of Proposition 11.3 at p. 349 is correct (statement p. 349, proof p. 350), and the Banach-to-normed generalization is accurately described. It also states the finrank convention, but that is not the text the book prints.

Verdict: FAIL

Reasons: the Statement "in all cases finrank E' = finrank E" is true only by the Mathlib convention that finrank is 0 for infinite-dimensional spaces, which the Statement does not state. Smallest fix: change the Statement to say "if E is finite-dimensional then finrank E' = finrank E" (or add "with the convention finrank = 0 for infinite-dimensional spaces"), and ideally split the Lean conjunct as `FiniteDimensional ℝ E → finrank ℝ E' = finrank ℝ E`. With either fix I would pass it: the rest matches Proposition 11.3, generalized to normed spaces with the sketch above.
