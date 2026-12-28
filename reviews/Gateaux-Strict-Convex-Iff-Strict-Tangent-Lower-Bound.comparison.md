# Fidelity comparison: Gateaux-Strict-Convex-Iff-Strict-Tangent-Lower-Bound

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises recorded before reading the Lean

Source read: Ekeland and Témam, Chapter I, §5.2, Definition I.5.2 (printed p. 23, PDF p. 38) and Proposition I.5.4, second part, equivalence (5.14) iff (5.15) with proof, printed p. 25 (PDF p. 40). Setting: F a Gâteaux-differentiable function of a convex set 𝒜 inside V into R, Gâteaux derivative in V* (continuous dual), defined by the right-hand directional derivative in every direction. Statement: F is strictly convex over 𝒜 iff F(v) > F(u) + ⟨F'(u), v − u⟩ for all u, v in 𝒜 with u ≠ v. Proof in the book: the converse writes the non-strict inequalities at the convex combination, noting they become strict for u ≠ v; the forward direction uses strictness of the convexity inequality.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E with `NormedAddCommGroup`, `NormedSpace ℝ` | ruled | Book: real t.v.s./l.c.s.; project default normed (plan.md section 14, functional analysis row). Restriction of class; flagged for the parent. |
| C, hC : Convex ℝ C | source | 𝒜 convex. |
| F : E → ℝ | source | "into R" (extended values replaceable by 0 where +∞, as in the sibling note). |
| F' : E → StrongDual ℝ E | source | Gâteaux differential in V*. |
| hderiv : ∀ x ∈ C, ∀ v, HasDerivAt (t ↦ F(x+tv)) (F' x v) 0 | source | Two-sided derivative equivalent to the right-hand one by linearity of F'(x). |
| StrictConvexOn ℝ C F ↔ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → F u + F' u (v − u) < F v | source | (5.14) iff (5.15), both directions, with u ≠ v. |

## Mathematical check

(⇒) For u ≠ v in C, the midpoint m satisfies F(m) < (F(u)+F(v))/2 by strict convexity; by the non-strict tangent bound at u towards m: F(u) + F'(u)(m − u) ≤ F(m), and F'(u)(m−u) = F'(u)(v−u)/2, so F(u) + F'(u)(v−u)/2 < (F(u)+F(v))/2, i.e. F(u) + F'(u)(v−u) < F(v). (⇐) z = au+bv with a,b>0, u≠v: z differs from u and v, so the strict tangent bounds at z hold, and the combination cancels the linear term and gives F(z) < aF(u)+bF(v). True.

## Traps

- Junk values: none (explicit witnesses, no fderiv, division, integrals).
- Vacuity: F = ‖x‖² on Hilbert space satisfies the hypotheses; for convex but not strictly convex F (a linear F) the right side fails, so the iff is not trivial.
- The Statement stands alone; Gâteaux derivative defined inline.
- Mathlib restatement: no.

Verdict: PASS

Reasons: exact match with (5.14) iff (5.15) of Proposition I.5.4, both directions, no added hypothesis. Normed-space restriction relies on the section 14 default and is flagged.
