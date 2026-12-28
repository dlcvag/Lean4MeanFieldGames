# Fidelity comparison: Conjugate-Extended-Integral

Auditor: claude (Anthropic family), 2026-11-22.

## What changed since the earlier audit

The earlier audit (22 November) passed this note and it was then held, not failed, so the objection to answer is the new stepping-stone rule: the Lean covers only real-valued Carathéodory integrands, a restricted case of the printed proposition. The Statement and the summary name the restriction (Carathéodory integrand, real valued), the Fidelity section says what the printed proposition covers (extended-real normal integrands on a bounded open Ω, u_0 in L^infinity) and that the Lean restricts the integrand and generalizes the space, and the statement is true as written (sketch below). So I now classify the restricting binders `ruled` by the decision of 22 November, and the earlier reservation is met.

## Source premises, reconstructed before reading the Lean

Source read: Ekeland and Témam (SIAM 1999), Chapter IX, Section 2, opening of Section 2 and (2.1)-(2.2) on printed p. 271, Proposition 2.1 and its proof, printed pp. 271-272 (PDF 286-287, images; PDF = printed + 15). Remark 2.1 and the start of Proposition 2.2 (printed pp. 273-274) I read in my earlier audit, not again today.

- Standing (p. 271): Ω bounded open in R^n; f a non-negative normal integrand on Ω × R^m (extended-real valued, measurable, lower semicontinuous in ξ); L^α(Ω)^m, 1 ≤ α ≤ ∞, in duality with L^{α'}(Ω)^m; F(u) = integral of f(x, u(x)) (2.1); F* its polar in this duality (2.2).
- Proposition 2.1: if there is u_0 in L^infinity with F(u_0) < +infinity, then for all u* in L^{α'}, F*(u*) = integral of f*(x; u*(x)) (2.3). The proof: Φ(x) = sup over ξ, Φ_n the max over norm ξ at most n, measurable selection ū_n with norm at most n, monotone convergence; the lower bound u_0 u* - f(x, u_0) is integrable. Remark 2.1: the hypothesis f ≥ 0 may be replaced by f(x, ξ) ≥ a(x) - b times a power of the norm, a in L^1.

## Statement and Lean

The Statement: (X, μ) sigma-finite; E a separable real inner product space; p, q Hölder conjugate in [1, infinity]; g real valued Carathéodory (a.e. strongly measurable in x for each ξ, continuous in ξ for a.e. x); (i) for every u in L^p the negative part of g(x, u(x)) has finite integral; (ii) some u_0 in L^p with g(x, u_0(x)) integrable. G(u) is the integral of the positive part minus that of the negative part. The conclusion is the equality of G* at the pairing functional of v with the integral of the positive part minus the negative part of g*(x, v(x)). The Lean (`Challenges/AnalysisBase/Convex/IntegralConjugate.lean`, `conjugate_extended_integral`) matches binder by binder: `conjugate f φ` is the supremum over x of φ x minus f x in EReal (`Spec/Convex/Basic.lean`); the pairing is Mathlib's `lpPairing` of the inner product; `EReal.toENNReal` takes the positive part of an extended real.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| X, MeasurableSpace X, μ | ruled | plan.md section 14 (The setting): general measures for Lp estimates; the book's Ω with Lebesgue measure is the identified use; the general statement is proved in the sketch. |
| SigmaFinite μ | ruled | plan.md section 14 (The setting): needed for the exhaustion in the sketch; automatic for the book's bounded Ω. |
| E with NormedAddCommGroup, InnerProductSpace ℝ E | ruled | plan.md section 14 (The setting): inner product space where its geometry is used; the book's R^m. |
| SeparableSpace E | ruled | plan.md section 14 (The setting): used for the countable dense set in the sketch, automatic for R^m. |
| p q, Fact (1 ≤ p), Fact (1 ≤ q), HolderConjugate p q | source | 1 ≤ α ≤ infinity and 1/α + 1/α' = 1 (p. 271), endpoints included. The Fact instances are typing. |
| g : X → E → ℝ | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): real valued instead of an extended-real normal integrand, the restriction named in the Statement and the Fidelity section. |
| hmeas : each x ↦ g x ξ is AEStronglyMeasurable | source | Measurability in x of a normal integrand; the a.e. strong form is Lean's standard notion. |
| hcont : for a.e. x, g x is Continuous | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): continuity in ξ replaces lower semicontinuity, part of the Carathéodory restriction. |
| hneg : for every u in L^p the integral of the negative part is not infinite | ruled | plan.md section 14 (The setting): replaces f ≥ 0 and the growth bound of Remark 2.1, both of which imply it; it is what the proof uses (sketch). |
| hu₀ : some u₀ in L^p with g(x, u₀(x)) integrable | ruled | plan.md section 14 (The setting): the book has u_0 in L^infinity with F(u_0) finite; on a finite measure space that implies this, so the Lean is more general; sketch below. |
| v : Lp E q μ | source | u* in L^{α'} (p. 271). |
| Conclusion: G*(pairing of v) equals the extended integral of g*(x, v(x)) | source | Equation (2.3), with the extended-integral convention for a function whose negative part is integrable. |

## Constants and witnesses

An equality in EReal for the given v; no constants. u_0 occurs only in a hypothesis. Same as the book.

## Proof sketch that the generalized statement is true

Let u in L^p and v in L^q. Set m_0(x) = <v(x), u_0(x)> - g(x, u_0(x)), in L^1 by Hölder and (ii). Fenchel-Young gives <v(x), u(x)> - g(x, u(x)) at most g*(x, v(x)) pointwise; g*(x, v(x)) ≥ m_0(x), so the integral of g* is defined in (-infinity, +infinity]. By (i) the integral of g(x, u(x)) has finite negative part, so G(u) is in (-infinity, +infinity] and integrating gives <v, u> - G(u) at most the integral of g*(x, v(x)); this is the inequality "left at most right". For the reverse, take a countable dense set d_k of E (separability), Φ_n(x) = max of m_0(x) and the maximum over k ≤ n of <v(x), d_k> - g(x, d_k), which increases pointwise to g*(x, v(x)) by continuity of g(x, ·) for a.e. x and density. Choose a measurable index k_n(x) attaining the max (or u_0(x) where m_0 wins), and set u_{n,j} = d_{k_n(·)} on X_j and u_0 on the complement, for an exhaustion X_j of X by sets of finite measure (sigma-finiteness; for p = infinity bounded constants suffice). These lie in L^p, <v, u_{n,j}> - G(u_{n,j}) is the integral of Φ_n on X_j plus that of m_0 off X_j, and it increases to the integral of g*(x, v(x)) by monotone convergence, since m_0 is integrable. So the supremum equals the integral. The same argument covers p = 1 and p = infinity.

## Traps

- Junk values: the left side uses lintegral of ofReal of the positive and negative parts, so no Bochner zero fallback occurs; EReal subtraction is infinity minus a finite value, never infinity minus infinity, since (i) bounds the negative part of G and m_0 bounds that of g*; EReal.toENNReal only truncates at 0, correct for a positive or negative part. Measurability of x ↦ g(x, u(x)) and of g*(x, v(x)) follows from the Carathéodory conditions and separability, so the lintegrals are honest integrals.
- Vacuity: (i) and (ii) are satisfiable and not trivial (g = norm ξ squared on L^2; norm ξ to the power r with r > p on a finite measure space, where G is infinity for some u). The conclusion has different expressions on the two sides.
- Scope: this is the Carathéodory case of Proposition IX.2.1 with more generality in X, E and u_0. It does not cover extended-valued normal integrands such as constraint indicators. The Fidelity section says so; the book of results should not suggest it is all of Proposition IX.2.1, and per the ruling it does not count as the source's result.
- Readability: the Statement defines G, g* and the pairing; the conjugate is a link. Only LaTeX.
- Mathlib restatement: no (a long solution with measurable selection by hand); the note has no restates_mathlib field and needs none.

Verdict: PASS

Reasons: the restriction to real-valued Carathéodory integrands is named in the Statement and in the Fidelity section, which also says what the printed proposition covers; every other binder is the book's hypothesis or a generalization allowed by section 14 with a proof sketch given; the extended-real bookkeeping is correct.
