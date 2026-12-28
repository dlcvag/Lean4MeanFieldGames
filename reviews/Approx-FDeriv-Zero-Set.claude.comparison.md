# Fidelity comparison: Approx-FDeriv-Zero-Set

Auditor: claude (Anthropic family), 2026-11-27. Re-audit of the note as corrected in commit e58bc535.

Verdict: PASS. Both Lean declarations state the note's two forms under the hypothesis that f is a.e. measurable, which is the source-error reading of Evans–Gariepy Theorem 6.3 recorded in misprint row 1 and finding EG-6-3-MEASURABILITY and disclosed in the Fidelity section. Some measurability is necessary for the existence reading (Vitali counterexample, which I confirm); a.e. measurability of f is a natural sufficient form (it implies the exact condition, null-measurability of {f = 0}). The Statement is true.

## Source premises, written before reading the Lean

Source checked: Evans and Gariepy (2015), Section 6.1.3, printed p. 262. Definition 6.1 takes any f : ℝ^n → ℝ^m and defines approximate differentiability through approximate limits (Section 1.7, Lebesgue outer measure). Theorem 6.3: an approximate derivative is unique and, in particular, ap Df = 0 L^n-a.e. on {f = 0}; the printed proof shows uniqueness only. No measurability is assumed in the section; Theorem 1.35 (density) assumes measurable sets. Quantifiers: every f, a.e. x in {f = 0}.

## Note against Lean

Statement: f a.e. measurable; (1) for a.e. x in {f = 0}, 0 is an approximate Fréchet derivative at x; (2) for a.e. x in ℝ^n, f(x) = 0 implies the same. Lean `AnalysisBase.Lp.ae_hasApproxFDerivAt_zero`: `(hf : AEMeasurable f volume) : ∀ᵐ x ∂volume.restrict {x | f x = 0}, HasApproxFDerivAt f 0 x`; `ae_hasApproxFDerivAt_zero_of_eq_zero`: same hypothesis, `∀ᵐ x ∂volume, f x = 0 → HasApproxFDerivAt f 0 x`. Forms (1) and (2) match, and are equivalent because {f = 0} is null-measurable (`ae_restrict_iff'₀`). `HasApproxFDerivAt` uses outer measure of the bad set in closed balls, divided by the positive finite ball measure; it matches Definition 6.1 with the quotient written as ε‖y − x‖ < ‖·‖ to avoid y = x.

## Is the added hypothesis necessary? Own check

Existence reading with f a.e. measurable: {f = 0} is the preimage of the closed set {0}, hence null-measurable; a.e. point of it is a density point, and the bad set for any ε lies in {f ≠ 0}, of density 0 there. True.

Without measurability it fails: f = 0 on a Vitali set V ⊂ [0,1], 1 elsewhere; for x in V the bad set contains B(x,r) ∖ V, of full outer measure 2r, so 0 is an approximate derivative at no point of V = {f = 0}, which has positive outer measure. So a measurability hypothesis is necessary. a.e. measurability of f is stronger than needed (the exact condition is null-measurability of the zero set, see the companion note Approx-FDeriv-Zero-Set-NullMeasurable), but it is the standard hypothesis and the Fidelity section claims only that "some measurability is needed", which is accurate.

## Table of binders

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n m : ℕ | source | Definition 6.1 |
| f : ℝ^n → ℝ^m | source | Definition 6.1 and Theorem 6.3 |
| hf : f a.e. measurable | ruled | Source-error reading: plan.md section 10 Misprints rule decided by the owner 23 November 2026, misprint row 1 of paper_registry/misprints/EvansGariepy2015.md and finding EG-6-3-MEASURABILITY (kind source-error); necessary in some form by the Vitali check above |
| conclusion (1): a.e. on {f = 0}, HasApproxFDerivAt f 0 x | source | Theorem 6.3, second assertion, existence reading recorded in the finding |
| conclusion (2): a.e. x, f x = 0 implies HasApproxFDerivAt f 0 x | source | Same assertion, unrestricted a.e. form, equivalent to (1) given hf |

## Constants and witnesses

None.

## Traps and checks

- Junk values: none (positive finite denominators; outer measure as in the source).
- Vacuity: every measurable f qualifies.
- No challenge: stated in the note, because HasApproxFDerivAt is not in a challenge.
