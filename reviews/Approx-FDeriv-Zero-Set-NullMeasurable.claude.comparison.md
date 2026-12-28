# Fidelity comparison: Approx-FDeriv-Zero-Set-NullMeasurable

Auditor: claude (Anthropic family), 2026-11-27. Re-audit of the note as corrected in commit e58bc535.

Verdict: PASS. The note now states the source-error reading of Evans–Gariepy Theorem 6.3 openly: its Fidelity section says the printed theorem has no measurability hypothesis and proves only uniqueness, adds null-measurability of the zero set because the existence reading is false without it, and cites misprint row 1 and finding EG-6-3-MEASURABILITY (kind source-error), as plan.md section 10 requires. I agree the hypothesis is necessary: I confirm the Vitali counterexample and, further, that the conclusion forces the zero set to be null-measurable, so the hypothesis is exactly the right one. The Statement is true, and the Lean states it.

## Source premises, written before reading the Lean

Source checked: Evans and Gariepy (2015), `literature/books/foundations/EvansGariepy2015.pdf`, Section 6.1.3, printed p. 262. Definition 6.1: f : ℝ^n → ℝ^m (no measurability) is approximately differentiable at x if there is a linear L with ap lim_{y→x} abs(f(y) − f(x) − L(y − x))/abs(y − x) = 0; approximate limits are those of Section 1.7, defined through Lebesgue outer measure of sets. Theorem 6.3: "An approximate derivative is unique and, in particular, ap Df = 0 L^n-a.e. on {f = 0}." The proof treats uniqueness only. Quantifiers: for every f, for L^n-a.e. x in {f = 0}. No standing assumption of Section 6.1.3 supplies measurability.

Two readings: (a) existence: for a.e. x in {f = 0}, 0 is an approximate derivative; (b) wherever f is approximately differentiable on {f = 0}, the derivative is 0 a.e. The note takes (a). Under measurability (a) implies (b) by uniqueness, so (a) is the stronger, and the one later used for Sobolev and BV functions.

## Note against Lean

Statement: n, m in ℕ, f : ℝ^n → ℝ^m with Z = {f = 0} null-measurable for Lebesgue measure; then for a.e. x in Z, 0 is an approximate Fréchet derivative of f at x. Lean `AnalysisBase.Lp.ae_hasApproxFDerivAt_zero_of_nullMeasurableSet`: `(hZ : NullMeasurableSet {x | f x = 0} volume) : ∀ᵐ x ∂volume.restrict {x | f x = 0}, HasApproxFDerivAt f 0 x`. `HasApproxFDerivAt` (`lean/AnalysisBase/Spec/Lp/Approximate.lean`) asks, for every ε > 0, that volume(closedBall x r ∩ {ε‖y − x‖ < ‖f y − f x − L(y − x)‖}) / volume(closedBall x r) → 0 as r → 0⁺; `volume` of an arbitrary set is Lebesgue outer measure, as in Evans–Gariepy, and the denominator is positive and finite for r > 0, so the ENNReal division has no junk. With hZ, `volume.restrict Z` is honest restricted measure. No challenge exists (HasApproxFDerivAt is not in a challenge), as the note says.

## Is the added hypothesis necessary? Own check

Sufficiency: almost every point of the null-measurable Z is a Lebesgue density point of Z (Theorem 1.35 applied to a measurable set a.e. equal to Z); at such x, f(x) = 0 and {y : ε‖y − x‖ < ‖f(y)‖} ⊂ Z^c has density 0.

Necessity (Vitali, n = m = 1): f = 0 on a Vitali set V ⊂ [0,1], 1 elsewhere. V^c has full outer measure in every interval, so for x in V the bad set contains B(x,r) ∖ V of outer measure 2r: 0 is an approximate derivative at no point of V, which has positive outer measure. Confirmed.

Exact necessity: suppose the conclusion holds. For each k let S_k = {abs(f) > 1/k}; at a good x, S_k ∩ B(x,r) lies in the bad set for ε = 1 once r < 1/k, so S_k has outer density 0 at a.e. x in Z. Let W_k be a measurable hull of S_k and A_k the measurable set of density-0 points of W_k. Then Z ∖ A_k is null, and A_k ∩ S_k ⊂ A_k ∩ W_k is null by the density theorem. With B = ∩_k A_k, Z ∖ B is null and B ∖ Z ⊂ ∪_k (A_k ∩ S_k) is null, so Z is null-measurable. Thus null-measurability of {f = 0} is equivalent to the conclusion; the Fidelity's "exact minimal" is justified.

## Table of binders

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n m : ℕ | source | ℝ^n, ℝ^m of Definition 6.1 |
| f : ℝ^n → ℝ^m | source | Definition 6.1 and Theorem 6.3 |
| hZ : {f = 0} null-measurable | ruled | Source-error reading: plan.md section 10 Misprints rule decided by the owner 23 November 2026, misprint row 1 of paper_registry/misprints/EvansGariepy2015.md and finding EG-6-3-MEASURABILITY (kind source-error); necessary and sufficient by my check above |
| conclusion: a.e. on {f = 0}, HasApproxFDerivAt f 0 x | source | Theorem 6.3, second assertion, existence reading recorded in the same finding |

## Constants and witnesses

None.

## Traps and checks

- Junk values: ENNReal division only by positive finite ball measures; outer measure on arbitrary sets, as in the source.
- Vacuity: hZ holds for every measurable f; f = 0 gives a nontrivial instance.
- Restriction disclosure: the added hypothesis is named in the title, Statement and Fidelity.
