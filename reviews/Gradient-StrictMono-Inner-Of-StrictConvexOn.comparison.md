# Fidelity comparison: Gradient-StrictMono-Inner-Of-StrictConvexOn

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises recorded before reading the Lean

Source read: Ekeland and Témam, Chapter I, §5.2, Propositions I.5.4 and I.5.5, printed pp. 24–26 (PDF pp. 39–41). As for the sibling notes, the book has no statement that the gradient of a strictly convex function is strictly monotone, and no inner-product (Riesz) form. Printed material: strict tangent bound (5.15) and non-strict monotone derivative (5.20), in terms of the duality pairing between V and V*. The note is an inner-product specialization of a derived result and cites Prop. 5.4 as "cf.". Mathematics verified independently.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, `NormedAddCommGroup E`, `InnerProductSpace ℝ E` | ruled | Real inner product space (not assumed complete): the project's setting for geometry (plan.md section 14: inner product space where its geometry is used). Riesz identification for a gradient is where the inner product is used. |
| s, hf : StrictConvexOn ℝ s f | standing | Strict convexity on s (convex by Mathlib's definition; the printed Statement does not say s convex, but the result holds either way, see below). |
| f : E → ℝ | typing | Real-valued. |
| p q, hp, hq, hpq : p ≠ q | standing | Distinct points of s. |
| gp gq : E | typing | Gradients. |
| hgp : HasFDerivAt f (innerSL ℝ gp) p, hgq likewise at q | standing | Fréchet derivative represented by gp: Df(p)(v) = ⟨gp, v⟩, exactly the printed hypothesis. |
| conclusion 0 < inner (gp − gq) (p − q) | standing | ⟨gp − gq, p − q⟩ > 0. |

## Mathematical check

innerSL ℝ g is the functional v ↦ ⟨g, v⟩, so (innerSL gp − innerSL gq)(p − q) = ⟨gp − gq, p − q⟩. The claim is the instance of the true sibling theorem (g(t) = f(q + t(p − q)) strictly convex on [0,1] with g'(0) < g(1) − g(0) < g'(1)). The needed inequality along the segment holds whether or not s is convex since f is total on E, so the statement is true as printed whichever reading of "strictly convex on s" is taken. No completeness is needed: gp, gq are given, not produced by Riesz.

## Traps

- Junk values: none; explicit `HasFDerivAt`, no `fderiv`.
- Vacuity: f = ‖x‖²/2, g_x = x.
- The Statement stands alone; the gradient representation is spelled out. Mathlib's `inner ℝ` is the real inner product (conjugation irrelevant over R).
- Mathlib restatement: no; project corollary of the sibling theorem.

Verdict: PASS

Reasons: Lean and Statement agree, true statement, no hidden hypothesis. Caveat flagged: the source does not print this statement; it is derived from (5.15) and the pairing identification.
