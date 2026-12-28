# Fidelity comparison: Norm-As-Maximum-Over-Dual-Ball

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: only the label `restates_mathlib: exists_dual_vector''` was added; the earlier PASS stands and the label checks out (below).

## Source premises (reconstructed before reading the Lean)

Brezis, Corollary 1.4, formula (6), printed p. 4 (PDF 19, read; offset 15 confirmed), using Corollary 1.3 on p. 3. E is a normed vector space (real), E' its continuous dual with the dual norm. For every x in E, the norm of x equals the supremum over f in E', norm f <= 1, of abs of the pairing, and the supremum is attained (a maximum). Remark 3 contrasts this with the dual norm (5), whose supremum need not be attained.

## Binder table (isGreatest_abs_apply_closedUnitBall_dual)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E with NormedAddCommGroup, NormedSpace R | source | Real normed space, no completeness, as in the book. |
| x : E | source | "for every x in E". |
| conclusion IsGreatest of the image of the closed unit ball of StrongDual R E under f -> abs (f x), with greatest element norm x | source | Says norm x is attained and is an upper bound: exactly sup = max = norm x of (6), stated without any supremum convention. |

Constants and witnesses: the maximizing functional depends on x; no constants.

## Traps

- Junk values: none; IsGreatest is used instead of sSup. The set is nonempty (contains 0) and bounded by norm x.
- Vacuity: E = {0} gives the set {0} with greatest element 0; nontrivial otherwise (needs Hahn-Banach).
- Restriction of the class: none. Extra hypotheses: none.
- Readability: the Statement defines E, x, the set, and spells out both halves; E^* and its norm are standard.

## restates_mathlib check

The proof (lean/AnalysisBase/FunctionalAnalysis/HahnBanachBasics.lean) takes `exists_dual_vector''` (Mathlib/Analysis/Normed/Module/HahnBanach.lean line 85: for every x there is g in StrongDual with norm g <= 1 and g x = norm x) for membership of the greatest element, and `ContinuousLinearMap.le_opNorm` for the upper bound. The note's conclusion is that Mathlib theorem repackaged as IsGreatest, plus the one-line operator-norm bound. The label is correct.

Verdict: PASS

Reasons: the Lean `IsGreatest` is the book's "sup = max = norm x" without ambiguity; scalars and hypotheses are those of Corollary 1.4; the Mathlib claim is accurate.
