# Fidelity comparison: Fderiv-StrictMono-Of-StrictConvexOn

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises recorded before reading the Lean

Source read: Ekeland and Témam, Chapter I, §5.2, Proposition I.5.4 (printed pp. 24–25, PDF pp. 39–40), Proposition I.5.5 (pp. 25–26, PDF pp. 40–41) and Definition I.5.2 (p. 23, PDF p. 38). The book proves: for a Gâteaux-differentiable F on a convex set, F convex iff F(v) ≥ F(u) + ⟨F'(u), v − u⟩ (5.12 iff 5.13), and strict convexity iff the strict inequality for u ≠ v (5.14 iff 5.15); and F convex iff F' monotone (5.20). The statement of THIS note, that a strictly convex function has a strictly monotone derivative, does not appear in the book. Only its non-strict analogue (5.20) does. The note cites Prop. 5.4 as "cf." and says it is strengthened. So the note is a derived result, and the source gives no printed claim to match; I verified the mathematics independently.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, `NormedAddCommGroup E`, `NormedSpace ℝ E` | ruled | Book setting is a t.v.s./l.c.s.; project default is normed spaces (plan.md section 14, functional analysis row). Flagged for the parent. |
| s : Set E, hf : StrictConvexOn ℝ s f | source | Strict convexity on s (Mathlib's definition includes convexity of s). The printed Statement does not say that s is convex; the statement stays true when s is arbitrary and the inequality is only required for x ≠ y in s (see below), so no problem. |
| f : E → ℝ | typing | Real-valued function. |
| p q, hp : p ∈ s, hq : q ∈ s, hpq : p ≠ q | source | Distinct points of s. |
| fp fq : E →L[ℝ] ℝ, hfp, hfq : HasFDerivAt | standing | Fréchet differentiability at p and q. The book uses Gâteaux; Fréchet is stronger, hence a (disclosed) specialization, but the claim is not a book result and Fréchet is the usual hypothesis for gradients. See below. |
| conclusion 0 < (fp − fq)(p − q) | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): the strict version of (5.20) is not printed in the source (the note's Fidelity section says it is strengthened from the cited proposition; the note is tagged project-lemma; my own proof sketch is below). |

## My proof sketch

g(t) = f(q + t(p − q)) is strictly convex on [0,1] (inequality along the segment holds whether or not s is convex since f is total). g is differentiable at 0 and 1 with g'(0) = fq(p − q), g'(1) = fp(p − q) (chain rule from Fréchet derivatives). The slope s(t) = (g(t) − g(0))/t is strictly increasing, so g'(0) ≤ s(1/2) < s(1) = g(1) − g(0); symmetrically g(1) − g(0) < g'(1). Hence fq(p−q) < fp(p−q). True for any real normed space. For Gâteaux-only derivatives it would also hold (the proof only uses the derivative along the segment); the Lean is therefore a specialization of the true Gâteaux result, but this note makes no claim about Gâteaux.

## Traps

- Junk values: none (explicit `HasFDerivAt` witnesses, no `fderiv`, no division).
- Vacuity: f = ‖x‖² on a Hilbert space satisfies all hypotheses.
- The Statement stands alone and is true as printed; every symbol is defined.
- Mathlib restatement: the proof uses Mathlib's one-variable `StrictConvexOn.lt_slope_of_hasDerivAt` and `slope_lt_of_hasDerivAt` plus the chain rule; not a one-lemma restatement. No `restates_mathlib`.
- Source mismatch: the note's source line cites Prop. 5.4 for a statement that is not printed there; the claim is an addition. The note says "strengthened to strict convexity and strict monotonicity", which is honest.

Verdict: PASS

Reasons: the Lean and the printed Statement agree, and the statement is true (sketch above). The source does not print this statement, only the non-strict analogue (5.20) and the strict tangent bound (5.15) from which it follows by adding two inequalities. If the panel's rule is that every note must match a printed source statement, this note and its three siblings would instead be classed as additions with no source; I flag that to the parent.
