# Fidelity comparison: Surjective-Iff-Adjoint-Bounded-Below

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: the earlier FAIL was only that the Lean takes bounded operators where Brezis has closed densely defined operators, with no ruling; the title now says "Bounded Operator", the Statement says "continuous linear operator", the Fidelity section says the source is for densely defined closed unbounded operators and this is specialized, and the ruling of 22 November 2026 on stepping stones now exists. The earlier objection no longer stands.

## Source premises (reconstructed before reading the Lean)

Brezis, Section 2.7, Theorem 2.20, printed p. 47 (PDF 62, read; offset 15 confirmed). E, F Banach spaces; A : D(A) in E -> F unbounded linear, densely defined and closed; adjoint A* on D(A*) in F'. Equivalent: (a) A surjective; (b) there is a constant C with norm v <= C norm A*v for all v in D(A*); (c) N(A*) = {0} and R(A*) closed in E'. Bounded operators are the case D(A) = E.

## Binder table (surjective_iff_adjoint_bounded_below)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, F with NormedAddCommGroup, NormedSpace R, CompleteSpace | source | Real Banach spaces. |
| A : E ->L[R] F | ruled | Restricts the source's closed densely defined operators to bounded everywhere-defined ones. Named in the title and Statement, the Fidelity section says the source's theorem is for unbounded closed operators, the Statement is true as written: decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). |
| part 1: Surjective A iff there is C with norm v <= C * norm (A* v) for all v in StrongDual R F | source | (a) iff (b). A* is `A.precomp R`, v maps to v composed with A. |
| there is C, and 0 < C | typing | Book: "a constant C". A larger positive constant also works. |
| part 2: Surjective A iff ker A* = bottom and IsClosed (range A*) | source | (a) iff (c). |

Constants: C may depend on A only, not on v, as in the source.

## Truth of the restricted Statement (own sketch)

(a) implies (b): A surjective between Banach spaces is open, so some ball of radius c in F lies in the image of the unit ball of E; then norm (A* v) >= c norm v. (b) implies (c): A* injective and bounded below, so its range is complete, hence closed. (c) implies (a): the closed range theorem gives R(A) = N(A*)-perp = {0}-perp = F, using R(A) closed because R(A*) is closed.

## Traps

- Junk values: none; A* is the genuine Banach adjoint, ker is the genuine kernel, norms are genuine.
- Vacuity: A = identity.
- Mathlib restatement: no.

Verdict: PASS

Reasons: all three stepping-stone conditions hold. Findings, not blockers: the Fidelity section opens "This is Brezis, Theorem 2.20 ... specialized"; "a restricted case of Theorem 2.20" is plainer. The alias "Brezis Theorem 2.20" labels the note as the full theorem; consider "Brezis Theorem 2.20 (bounded case)". The inventory row of the full Theorem 2.20 stays open per the ruling.
