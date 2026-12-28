# Fidelity comparison: Riesz-Compact-Ball-Theorem

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: only the label `restates_mathlib: FiniteDimensional.of_isCompact_closedBall₀` was added; the earlier PASS stands and the label checks out.

## Source premises (reconstructed before reading the Lean)

Brezis, Theorem 6.5 (Riesz), printed p. 160 (PDF 175, read; offset 15 confirmed), after Riesz's Lemma 6.1. E is a normed vector space (no completeness). If the closed unit ball B_E is compact then E is finite-dimensional. Only this direction is printed; the converse is standard.

## Binder table (isCompact_closedBall_iff_finiteDimensional)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E with NormedAddCommGroup, NormedSpace R | source | Real normed space, as in the book. |
| conclusion forward: IsCompact (closedBall 0 1) implies FiniteDimensional R E | source | Theorem 6.5. |
| conclusion backward: FiniteDimensional R E implies IsCompact (closedBall 0 1) | ruled | The converse is not printed; it is a standard true fact (finite-dimensional real normed spaces are proper) that strengthens the conclusion without changing a hypothesis. Plan.md section 14 (The setting): the most general version prevails. Proof sketch: a finite-dimensional real normed space is linearly homeomorphic to R^k, closed balls are closed and bounded, hence compact by Heine-Borel; for E = {0} the ball is a point. |

No constants. Junk values: FiniteDimensional is a Prop (no finrank), so none. Vacuity: E = {0}, ball compact, finite-dimensional.

## restates_mathlib check

The proof (CompactOperatorBasics.lean) is `FiniteDimensional.of_isCompact_closedBall₀` (Mathlib/Analysis/Normed/Module/FiniteDimension.lean line 468: a compact closed ball of positive radius centred at 0 in a normed space over a nontrivially normed complete field implies FiniteDimensional; applied with radius 1) for the forward direction, and `isCompact_closedBall` through the ProperSpace instance of a finite-dimensional real normed space for the converse. Same content up to notation. The label is correct (it names the forward direction; the converse is the properness instance).

Verdict: PASS

Reasons: hypotheses identical to the source; the conclusion is the printed implication together with its standard true converse; the Fidelity section says so plainly; the Mathlib claim is accurate.
