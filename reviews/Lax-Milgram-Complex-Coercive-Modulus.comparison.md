# Fidelity comparison: Lax-Milgram-Complex-Coercive-Modulus

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: only the label `restates_mathlib: ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map` was added; the earlier PASS stands and the label claim checks out (below).

## Source premises (reconstructed before reading the Lean)

Brezis, Section 11.4, Proposition 11.29 (Lax-Milgram), inequality (18), printed p. 365 (PDF 380, read; offset 15 confirmed). H is a complex Hilbert space, T in L(H) (bounded, C-linear); hypothesis: abs of (Tu, u) >= alpha times the squared norm of u for all u, for some alpha > 0. Conclusion: T is bijective. The inner product in the book is linear in the first slot.

## Binder table (bijective_of_norm_inner_ge)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| H with NormedAddCommGroup, InnerProductSpace C, CompleteSpace | source | Complex Hilbert space. |
| T : H ->L[C] H | source | T in L(H). |
| alpha : R, hα : 0 < alpha | source | "for some alpha > 0". |
| h : for all u, alpha * norm u ^ 2 <= norm (inner (T u) u) | source | Inequality (18). Mathlib's inner product is conjugate-linear in the first slot, the book's in the second; the two values are complex conjugates, so the moduli agree. |
| conclusion Function.Bijective T | source | "T is bijective". |

No constants or witnesses. Junk values: none (a modulus of a complex number; no division, integral or supremum). Vacuity: T = identity, alpha = 1.

## restates_mathlib check

The proof (lean/AnalysisBase/FunctionalAnalysis/ComplexHilbert.lean) is `ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map` (Mathlib/Analysis/InnerProductSpace/Positive.lean, line 443: for RCLike scalars, complete E, f : E ->L E, c : NNReal with 0 < c and for all x, norm x ^ 2 * c <= norm (inner (f x) x), conclude IsUnit f) plus `ContinuousLinearMap.isUnit_iff_bijective`, with c := alpha and a commutation of the product. Same hypotheses and conclusion up to notation (IsUnit versus Bijective, order of factors, c : NNReal with alpha > 0). The label is correct.

Verdict: PASS

Reasons: the note, the Lean and Proposition 11.29 are the same statement; the Mathlib claim is accurate.
