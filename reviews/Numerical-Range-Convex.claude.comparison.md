# Claude audit of Numerical-Range-Convex

Auditor: claude (Anthropic family), 4 December 2026. Note authored by antigravity. Audited on `main` at 46e0035d.

## Premises (source first)

Brezis (2011), §11.4, printed pp. 367-368, read in the text extracted from `literature/books/foundations/Brezis2011.pdf`.

- Setting: H a Hilbert space over C; T ∈ L(H), a bounded linear operator; W(T) = {(Tu, u) ; u ∈ H, |u| = 1}, with Brezis's inner product linear in the first slot.
- Proposition 11.33, last clause: "In addition, W(T) is convex" (Toeplitz-Hausdorff; Brezis refers to Halmos for the proof).
- No constants.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| `H`, `NormedAddCommGroup H`, `InnerProductSpace ℂ H` (no completeness) | ruled (plan.md section 14: complex inner product space in place of a complex Hilbert space; own proof sketch below) |
| `T : H →L[ℂ] H` | source (T ∈ L(H)) |
| conclusion: `Convex ℝ (numericalRange T)` | source |

## Proof sketch for dropping completeness

Convexity is a statement about two points z0 = ⟪u0, T u0⟫ and z1 = ⟪u1, T u1⟫ of W(T) at a time. Let M be the span of u0 and u1 (dimension at most 2, so complete) and P the orthogonal projection on M, which exists for finite-dimensional M in any inner product space. For unit u ∈ M, ⟪u, T u⟫ = ⟪u, P T u⟫, so W(PT restricted to M) ⊂ W(T) and contains z0 and z1. The numerical range of an operator on a space of dimension at most 2 is an elliptical disc, a segment or a point (the classical two-dimensional case), hence convex, so the segment [z0, z1] lies in W(T). Completeness is never used. The generality costs nothing in readability.

## Definitions

`numericalRange T = {z : ∃ u, ‖u‖ = 1 ∧ ⟪u, T u⟫_ℂ = z}` (`Spec/FunctionalAnalysis/NumericalRange.lean`). Mathlib's inner product is conjugate-linear in the first slot, so ⟪u, Tu⟫ is Brezis's (Tu, u). Body, carrier (a set in C) and meaning agree; no arbitrary choice.

## Source against note, note against Lean

Match; the note says completeness is dropped. Convexity over R is the meaning of a convex subset of C.

## Vacuity, junk values, traps

No hypotheses. If H = 0, W(T) is empty and convex: true and harmless. No integrals, derivatives or divisions. No zero-argument `Prop` in the closure.

Verdict: PASS
