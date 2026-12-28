# Fidelity comparison: Gateaux-Strict-Convex-Iff-Strictly-Monotone-Derivative

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises recorded before reading the Lean

Source read: Ekeland and Témam, Chapter I, §5.2, Definition I.5.2 (printed p. 23, PDF p. 38), Propositions I.5.4 (pp. 24–25) and I.5.5 with proof (pp. 25–26, PDF pp. 40–41). Setting: F Gâteaux-differentiable function of a convex 𝒜 inside V into R, derivative in V* (continuous dual), defined by right-hand directional derivatives. Proposition I.5.5 prints only the NON-strict equivalence: F convex iff F' monotone. The book has no strict version of (5.20): the note is an addition and says so ("omits both directions of the strict counterpart"). I verified that statement is correct against the page: p. 26 shows only the convex-iff-monotone equivalence. So there is no printed source statement for this note to match; I check the mathematics instead.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E with `NormedAddCommGroup`, `NormedSpace ℝ` | ruled | Book setting t.v.s./l.c.s.; project default normed (plan.md section 14). Flagged. |
| C, hC : Convex ℝ C | source | 𝒜 convex (as in Prop. 5.5). |
| F : E → ℝ | source | "into R". |
| F' : E → StrongDual ℝ E | source | Gâteaux differential. |
| hderiv | source | Same hypothesis as Prop. 5.5, two-sided form equivalent to the right-hand definition by linearity. |
| StrictConvexOn ℝ C F | standing | Strict analogue of "F convex", as in (5.14). |
| ∀ u ∈ C, ∀ v ∈ C, u ≠ v → 0 < (F' u − F' v)(u − v) | standing | Strict analogue of (5.20), with u, v in 𝒜 not V. Not printed. |
| iff | standing | Both directions not printed; both proved. |

## My proof of the statement (independent of the Lean)

(⇒) Strict tangent bounds from (5.15) at (u,v) and (v,u), added, give 0 < (F'(u) − F'(v))(u − v) for u ≠ v. (⇐) For u ≠ v in C, φ(t) = F(u + t(v−u)) is differentiable on [0,1] with φ'(t) = F'(z_t)(v−u); for s < t, φ'(t) − φ'(s) = (F'(z_t) − F'(z_s))(z_t − z_s)/(t − s) > 0 since z_t ≠ z_s. So φ' is strictly increasing on [0,1] and φ is strictly convex there; this is exactly strict convexity of F along each segment in C, i.e. StrictConvexOn. True.

## Traps

- Junk values: none; no fderiv, integrals, division.
- Vacuity: ‖x‖² has F'(x) = 2⟨x,·⟩ and satisfies both sides; a linear F satisfies neither.
- The Statement stands alone.
- The note's Fidelity section is accurate about the book: the strict companion is an addition.
- Mathlib restatement: no.

Verdict: PASS

Reasons: the printed Statement and the Lean agree, the claim is true (proof above), and its two ingredients are printed in the source (5.15, and the structure of the proof of 5.5). The one caveat is that the source does not print this result; if the panel requires a printed source statement for every note this must be treated as an addition without source, and I flag that to the parent. Normed-space restriction relies on the section 14 default.
