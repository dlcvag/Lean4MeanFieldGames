# Fidelity comparison: Closed-Sum-Distance-Estimate

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Statement or any Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and PDE* (2011), Corollary 2.11, printed p. 38 (PDF p. 53 of `literature/books/foundations/Brezis2011.pdf`; I confirmed printed = PDF − 15 at this page, where the PDF page shows the printed number 38). It sits under Theorem 2.10 (printed p. 37, PDF 52), whose assumptions it reuses: E is a (real) Banach space, G and L are closed linear subspaces, and G + L is also closed. Conclusion: there is a single constant C (independent of x; Theorem 2.10 gives C ≥ 0) with dist(x, G∩L) ≤ C (dist(x,G) + dist(x,L)) for every x in E. Chapter 2 works with real Banach spaces. G and L both contain 0, so all three distances are distances to nonempty sets. The book's proof uses the decomposition of Theorem 2.10 (a consequence of the open mapping theorem). Remark 7 says the converse also holds; that is not part of the corollary.

## Binder and hypothesis table

Declaration: `AnalysisBase.FunctionalAnalysis.closed_sum_distance_estimate` (challenge `Challenges.AnalysisBase.FunctionalAnalysis.ClosedRange`; I compared the challenge text with the signature printed in the note: identical).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | typing | Carrier of the space. |
| `[NormedAddCommGroup E]` | standing | Banach space E: norm structure (Chapter 2 standing convention). |
| `[NormedSpace ℝ E]` | standing | Real scalars; Brezis works over R. |
| `[CompleteSpace E]` | source | Theorem 2.10 and so Cor 2.11 assume E Banach (open mapping theorem needs completeness). |
| `G L : Submodule ℝ E` | typing | The two linear subspaces. |
| `hG : IsClosed (G : Set E)` | source | G closed, Theorem 2.10. |
| `hL : IsClosed (L : Set E)` | source | L closed, Theorem 2.10. |
| `hGL : IsClosed ((G ⊔ L : Submodule ℝ E) : Set E)` | source | G + L closed, Theorem 2.10. `G ⊔ L` is the algebraic sum of subspaces. |
| conclusion `∃ C ≥ 0` | source | A constant independent of x; C ≥ 0 is the sign the source's constant has (and is harmless: a negative C would make the right side negative). |
| conclusion `∀ x : E` | source | Source quantifies over all x in E, after the constant. |
| conclusion `Metric.infDist x (G ⊓ L : Set E) ≤ C * (infDist x G + infDist x L)` | source | Literally (14). |

## Constants and witnesses

The only witness is C. It is quantified before x, so it depends on E, G, L but not on x, which matches (14) ("there exists a constant C such that ... for all x"). The note's proof idea gives C = 1 + C₀ with C₀ the open-mapping constant; the Lean proof does the same (`1 + C₀`).

## Traps

- Junk values: `Metric.infDist x S` is 0 for S empty. G, L and G ⊓ L all contain 0, so none of the three sets is empty and infDist is the real distance. No other partial operation is present. This does not arise.
- Wrong topology: the closedness hypotheses are norm-closedness (Banach space norm topology), as in the source; no weak topology occurs.
- Vacuity: hypotheses are satisfiable (G = L = {0}, or G = E). The conclusion is not trivial: it is a quantitative bound whose proof needs completeness (the proof body uses the open mapping theorem for G × L → G ⊔ L).
- Restriction of the source's class: none. The statement has exactly the source's hypotheses and no more.
- Generalization: none (the Lean is for real Banach spaces, as the source).
- Definitions: only Mathlib's `Metric.infDist`, `Submodule` sup and inf, `IsClosed`; each means what the source means. The coercion `(G ⊓ L : Set E)` is the set intersection of the subspaces.
- Standalone Statement: every symbol used (E, G, L, G + L, dist, G ∩ L) is standard and self-explanatory; `dist(x, A)` as the infimum distance is conventional. No undefined symbol of concern.
- `restates_mathlib`: no. The proof (~80 lines) invokes Mathlib's open mapping step `exists_preimage_norm_le` and then does the book's computation; there is no Mathlib theorem that states this corollary.

Verdict: PASS

The Statement, the challenge signature and Brezis Corollary 2.11 (with the hypotheses of Theorem 2.10) agree binder by binder; all rows are source, standing or typing, every row is classified source, standing, typing or ruled, and the traps about infDist on empty sets and about topology do not arise.
