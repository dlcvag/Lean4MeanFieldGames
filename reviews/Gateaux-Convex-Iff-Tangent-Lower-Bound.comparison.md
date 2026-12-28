# Fidelity comparison: Gateaux-Convex-Iff-Tangent-Lower-Bound

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises recorded before reading the Lean

Source read: Ekeland and Témam, Chapter I, §5.2, Definition I.5.2 (printed p. 23, PDF p. 38) and Proposition I.5.4, equivalence (5.12) iff (5.13) with proof, printed pp. 24–25 (PDF pp. 39–40). Setting: F a Gâteaux-differentiable function of a convex set 𝒜 inside V into R. Definition I.5.2: F is a function of V into the extended reals; Gâteaux-differentiable at u means there is u* in V* (continuous dual) with right-hand directional derivative F'(u; v) = ⟨v, u*⟩ for all v in V. Proposition I.5.4: F is convex over 𝒜 iff F(v) ≥ F(u) + ⟨F'(u), v − u⟩ for all u, v in 𝒜. The book's proof of the converse writes the inequality at the convex combination and recombines; the forward direction restricts to the segment.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E with `NormedAddCommGroup`, `NormedSpace ℝ` | ruled | Book: real t.v.s./l.c.s.; project default normed (plan.md section 14, functional analysis row). Restriction of class; flagged for the parent. |
| C, hC : Convex ℝ C | source | 𝒜 convex. |
| F : E → ℝ | source | "into R". Extended-real F can be replaced by F with +∞ replaced by 0: on each ray from a point of C, F is finite near the point, so nothing relevant changes. |
| F' : E → StrongDual ℝ E | source | Gâteaux differential u* in V*. |
| hderiv : ∀ x ∈ C, ∀ v, HasDerivAt (t ↦ F(x+tv)) (F' x v) 0 | source | Two-sided derivative at 0 in all directions; equivalent to the right-hand definition by linearity of F'(x) (use v and −v). The note says so. |
| ConvexOn ℝ C F ↔ ∀ u ∈ C, ∀ v ∈ C, F u + F' u (v − u) ≤ F v | source | (5.12) iff (5.13), both directions. |

## Mathematical check

(⇒) φ(t) = F(u + t(v−u)) is convex on [0,1], φ'(0) = F'(u)(v−u) and the secant slope from 0 to 1 is at least the right derivative at 0: F'(u)(v−u) ≤ F(v) − F(u). (⇐) z = au + bv in C; write the tangent bounds at z towards u and v: F(z) + F'(z)(u − z) ≤ F(u), F(z) + F'(z)(v − z) ≤ F(v); multiply by a, b and add; the linear term a(u−z)+b(v−z)=0 vanishes, so F(z) ≤ aF(u)+bF(v). True. Edge case: u = v is trivial.

## Traps

- Junk values: none; no fderiv, integrals or division.
- Vacuity: ‖x‖² on a Hilbert space with F'(x) = 2⟨x,·⟩ satisfies the hypotheses; both sides of the iff are non-trivial.
- The Statement defines the Gâteaux derivative inline and stands alone.
- Mathlib restatement: no; the proof is the project's.

Verdict: PASS

Reasons: complete match with the (5.12) iff (5.13) of Proposition I.5.4, both directions, with all hypotheses of the source and none added. Normed-space restriction relies on the section 14 default and is flagged.
