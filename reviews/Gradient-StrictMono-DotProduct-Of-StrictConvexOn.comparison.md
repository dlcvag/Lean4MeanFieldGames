# Fidelity comparison: Gradient-StrictMono-DotProduct-Of-StrictConvexOn

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises recorded before reading the Lean

Source read: Ekeland and Témam, Chapter I, §5.2, Proposition I.5.4 (printed pp. 24–25, PDF pp. 39–40) and Proposition I.5.5 (pp. 25–26, PDF pp. 40–41). The book contains no coordinate/dot-product statement and no statement that the derivative of a strictly convex function is strictly monotone; it has the strict tangent bound (5.15) and the non-strict monotonicity (5.20). The note cites Prop. 5.4 only as "cf." and is a coordinate specialization of a sibling note that is itself derived from the source. So there is no printed statement to compare with; the mathematics is verified independently.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : ℕ | typing | Dimension; d = 0 is allowed and vacuous (p ≠ q impossible). |
| s : Set (Fin d → ℝ), hf : StrictConvexOn ℝ s f | standing | Strict convexity on s (convex by Mathlib's definition; the true statement does not need it, see sibling note). |
| f : (Fin d → ℝ) → ℝ | typing | Real-valued function on R^d. |
| p q, hp, hq, hpq : p ≠ q | standing | Distinct points of s. |
| gp gq : Fin d → ℝ | typing | Gradient coordinates. |
| hgp : HasFDerivAt f (∑ i, gp i • proj i) p, hgq likewise at q | standing | Fréchet differentiability with derivative v ↦ Σ gp_i v_i, which is the printed "Df(p)(v) = Σ (g_p)_i v_i". |
| conclusion 0 < (gp − gq) ⬝ᵥ (p − q) | standing | Dot-product form of strict monotonicity. |

## Mathematical check

Fin d → ℝ with the sup norm is a real normed space and every linear functional is of the form Σ g_i v_i; the claim is the instance of the sibling theorem (Fderiv-StrictMono-Of-StrictConvexOn) with fp = Σ gp_i proj_i and (fp − fq)(p − q) = Σ (gp_i − gq_i)(p_i − q_i) = (gp − gq)·(p − q). That sibling is true (g(t) = f(q + t(p − q)) is strictly convex on [0,1], g'(0) < slope < g'(1)). The statement is true as printed. The norm on R^d is irrelevant for the Fréchet derivative since all norms are equivalent.

## Traps

- Junk values: none; explicit `HasFDerivAt`, no `fderiv`, no division.
- Vacuity: f = Σ x_i²/2, g_x = x satisfies the hypotheses.
- The Statement stands alone and is readable ("represents the derivative in coordinates" is spelled out). The note's "Why it matters" mentions `Fin d → ℝ` in code: fine, outside the Statement.
- Mathlib restatement: no; it is a one-line corollary of the sibling project theorem, an internal specialization, not of a Mathlib lemma.

Verdict: PASS

Reasons: Lean and Statement agree; the claim is true. The source prints no such statement (it is a coordinate specialization of a derived result), so the correspondence to the book is only by derivation from (5.15); flagged for the parent.
