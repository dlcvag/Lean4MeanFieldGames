# Fidelity comparison: Adjoint-Surjective-Iff-Bounded-Below

Auditor: claude (Anthropic family), 2026-11-22.

## What changed since the earlier audit

The earlier audit passed it with a flagged judgment call (bounded instead of closed densely defined operators) and it was then held. Under the ruling of 22 November that restriction is allowed if the Statement names it, it is true as written, and the Fidelity section says the source's theorem is more general. The Statement says "continuous linear operator", the summary says "bounded linear operator", and the Fidelity section says the source treats densely defined closed unbounded operators and that the note specializes to continuous linear ones. The earlier reservation is met.

## Source premises, reconstructed before reading the Lean

Source read today: Brezis (2011), Theorem 2.21 on printed pp. 47-48 (PDF 62-63, text layer; PDF = printed + 15, confirmed at PDF 61 = printed 46), with Theorems 2.19 and 2.20 and Remarks 19 and 20 (the l^2 example with diagonal 1/n). Assumptions: E and F Banach spaces (real, Preface convention); A : D(A) in E → F an unbounded linear operator, densely defined and closed. Conclusion: equivalent are (a) A* is surjective, R(A*) = E'; (b) there is a constant C with norm u at most C times norm Au for all u in D(A); (c) N(A) = {0} and R(A) is closed. The book leaves the proof as an exercise. A bounded operator in the book's sense (p. 43) is the case D(A) = E; it is densely defined and closed (closed graph theorem), so the theorem applies to every A in L(E, F). The constant C is existentially quantified once, before u.

## Statement and Lean

The Statement: E, F real Banach spaces, A continuous linear with Banach adjoint (A* v)(x) = v(Ax); three equivalent properties with C > 0 in (b). The Lean (`adjoint_surjective_iff_bounded_below`, Challenges/AnalysisBase/FunctionalAnalysis/ClosedRange.lean) states `(Surjective (A.precomp ℝ) ↔ ∃ C > 0, ∀ u, ‖u‖ ≤ C * ‖A u‖) ∧ (Surjective (A.precomp ℝ) ↔ A.ker = ⊥ ∧ IsClosed A.range)`; `precomp` is f ↦ f.comp A on the strong duals, i.e. the Banach adjoint. The two conjuncts give the three-way equivalence. C > 0 versus "a constant": harmless, since C can be enlarged and any C works if E = {0}.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, NormedAddCommGroup E | typing | The Banach space E. |
| NormedSpace ℝ E | standing | Preface: all vector spaces are real. |
| CompleteSpace E | source | E is a Banach space. |
| F, NormedAddCommGroup F | typing | The Banach space F. |
| NormedSpace ℝ F | standing | Real scalars. |
| CompleteSpace F | source | F is a Banach space. |
| A : E →L[ℝ] F | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): a bounded operator, the case D(A) = E of the source's densely defined closed operators. |
| Conclusion (a) iff (b): surjective adjoint iff C > 0 with norm u at most C norm Au | source | (a) and (b); positivity of C is without loss. |
| Conclusion (a) iff (c): surjective adjoint iff ker A is zero and range closed | source | (a) and (c). |

## Constants and witnesses

The only constant is C, existential and independent of u, as in the source.

## Traps

- Junk values: none (no integral, finrank, supremum or division). The norm of Au is an honest norm. Closedness of the range is in the norm topology of F, as in the source; surjectivity of the adjoint is onto the whole strong dual E'.
- Vacuity: satisfiable (the identity on any Banach space makes all three conditions true) and falsifiable (Brezis Remark 20: A diagonal 1/n on l^2 is injective with dense, non-closed range, so (c) fails and A* is not surjective).
- Degenerate case E = {0}: A* surjective onto {0}, ker A trivial, range closed, any C works; consistent.
- Mathlib restatement: no. The proof uses the project's own closed range theorem and bounded-below lemmas.
- Readability: the Statement does not define N(A) and R(A), which are kernel and range (standard); fine.
- Per the ruling, this restricted case does not count as the source's Theorem 2.21 in coverage; the note's Fidelity section says "specialized", which is accurate. Its opening words "This is Brezis Theorem 2.21" would be better as "This proves the case D(A) = E of", a wording finding.

Verdict: PASS

Reasons: stepping stone: the restriction to bounded operators is named in the Statement and the Fidelity section, which says the source's theorem is for densely defined closed unbounded operators; the statement is true as written (the case D(A) = E of Theorem 2.21); no other binder differs from the source.
