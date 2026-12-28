# Fidelity comparison: Norming-Functional

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: only the label `restates_mathlib: exists_dual_vector''` was added; the earlier PASS stands. The label is acceptable as a direct corollary, with a reservation recorded below.

## Source premises (reconstructed before reading the Lean)

Brezis, Corollary 1.3, printed p. 3 (PDF 18, read; offset 15 confirmed). E a (real) normed vector space, E' its dual with the dual norm. For every x_0 in E there is f_0 in E' with norm f_0 = norm x_0 and pairing of f_0 with x_0 equal to the square of the norm of x_0. Existence only; Remark 2 notes f_0 is in general not unique (the set of such f_0 is the duality map F(x_0)).

## Binder table (exists_dual_norm_eq_and_apply_eq_norm_sq)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E with NormedAddCommGroup, NormedSpace R | source | Real normed space, no completeness. |
| x : E | source | "for every x_0 in E". |
| conclusion: there is f : StrongDual R E with norm f = norm x and f x = norm x ^ 2 | source | f_0 in E', norm f_0 = norm x_0, pairing = norm x_0 squared. |

Constants and witnesses: the witness f depends on x and is not unique; no constants.

## Traps

- Junk values: none (equations of real numbers). Vacuity: x = 0 gives f = 0; nontrivial for x != 0.
- Restriction of the class: none. Extra hypotheses: none. The Statement uses the dual norm without defining it, which is standard; the Fidelity section says it is the operator norm.

## restates_mathlib check

The proof takes `exists_dual_vector''` (Mathlib, HahnBanach.lean line 85: g with norm g <= 1 and g x = norm x), sets f = norm x times g, and verifies the norm equation with `le_opNorm` (about ten lines). So the result is Mathlib's norming functional rescaled by norm x, not literally the same statement: Mathlib gives norm at most 1 and value norm x; the note gives norm exactly norm x and value norm x squared. This is a thin corollary that uses the Mathlib theorem directly, which is what the exemption is for; the label is acceptable, but a reader should know it is a rescaling, not an identical restatement.

Verdict: PASS

Reasons: the note, the Lean and Corollary 1.3 say the same thing; no restriction; the Mathlib claim is accurate as a direct corollary.
