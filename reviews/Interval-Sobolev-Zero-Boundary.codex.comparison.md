# Interval-Sobolev-Zero-Boundary — fidelity comparison

Auditor: codex (OpenAI), 2026-11-23. Independent statement-fidelity audit under plan.md section 7. No other comparison was read.

## Source premises reconstructed first

This section was written from the original source before opening the note body, its Lean implementation, or its challenge. Citation checked: bibliography key `brezisFunctionalAnalysisSobolev2010` denotes H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), available at `literature/books/foundations/Brezis2011.pdf`. Chapter 8 section 8.2 begins on printed p. 202: I is a nonempty open interval, possibly unbounded; functions are real-valued Lebesgue-a.e. classes; W^{1,p} means u and a distributional derivative g lie in L^p, with the integration-by-parts identity for every C_c^1(I) test. The W^{1,p} norm is the sum of the two L^p norms (p. 203). Theorem 8.2 and Remark 5 identify a unique continuous representative on the closure; point values refer to it, never to arbitrary a.e. representatives.

Section 8.3 and Theorem 8.12, printed pp. 217-218: fix 1 <= p < infinity, any interval I and any u in W^{1,p}(I). W_0^{1,p}(I) is defined to be the W^{1,p}-norm closure of C_c^1(I). Then u belongs to that closure if and only if its continuous representative vanishes on the boundary. For a bounded interval (a,b), these are exactly u(a)=u(b)=0. The closure can equivalently be witnessed by a sequence of test functions whose function and derivative errors tend to zero. The source explicitly does not define W_0^{1,infinity} (footnote 10), so that endpoint is not asserted. The approximating sequence may depend on u,p,I.

## Binder and hypothesis inventory

Fixed real-scalar and Lebesgue-measure instances are standing source conventions, and `ENNReal` encodes the extended exponent range. No project-defined structures or bundles occur. Rows label repeated binders by their scope. Integration/lambda dummy variables merely select real points and carry no hidden hypotheses.

| Binder or hypothesis | Classification | Reason / source correspondence |
|---|---|---|
| `a : ℝ` | ruled | Finite left endpoint; plan.md section 7, bounded-interval decision of 22 November 2026; the Statement and Fidelity explicitly disclose the restriction. |
| `b : ℝ` | ruled | Finite right endpoint; plan.md section 7, bounded-interval decision of 22 November 2026. |
| `hab : a < b` | standing | Nonempty source interval. |
| `p : ℝ≥0∞` | source | Sobolev exponent. |
| `hp : 1 ≤ p` | source | The lower endpoint p=1 is included. |
| `hp_top : p ≠ ⊤` | source | Section 8.3 defines W_0^{1,p} only for finite p; footnote 10 explicitly excludes infinity. |
| `u : ℝ → ℝ` | source | The Sobolev function. |
| `g : ℝ → ℝ` | source | Its weak derivative. |
| `u_tilde : ℝ → ℝ` | standing | The continuous representative of Theorem 8.2 / Remark 5. |
| `hu : MemLp u p ...` | source | u in L^p(I). |
| `hg : MemLp g p ...` | source | u' in L^p(I). |
| `hu_weak` | source | Defining weak derivative identity. |
| Weak-derivative premise: `φ : ℝ → ℝ` | source | An arbitrary test function. |
| Weak-derivative premise: `ContDiff ℝ 1 φ` | source | C^1 test regularity. |
| Weak-derivative premise: `HasCompactSupport φ` | source | Compact support. |
| Weak-derivative premise: `tsupport φ ⊆ Ioo a b` | source | Support is contained in the open interval, as C_c^1(I) requires. |
| `hu_cont : ContinuousOn u_tilde (Icc a b)` | standing | Continuous representative on the closure. |
| `hu_ae : u =ᵐ[...] u_tilde` | standing | The representative agrees a.e. with u. |
| Conclusion: `∃ φ : ℕ → ℝ → ℝ` | source | A sequence realizing membership in the norm closure of C_c^1(I). |
| Smoothness: `∀ n : ℕ` | source | Every approximating test is C^1. |
| Smoothness: `ContDiff ℝ 1 (φ n)` | source | C^1 approximant regularity. |
| Compactness: `∀ n : ℕ` | source | Every approximant has compact support. |
| Compactness: `HasCompactSupport (φ n)` | source | Compact test support. |
| Support containment: `∀ n : ℕ` | source | Every approximant is supported inside the open interval. |
| Support containment: `tsupport (φ n) ⊆ Ioo a b` | source | The source C_c^1(I) condition, not merely support in the closed interval. |
| Function error limit: `n : ℕ` | typing | Index of the norm-convergent sequence. |
| Function error integrand: `x : ℝ` | typing | Evaluation point in the L^p norm. |
| Derivative error limit: `n : ℕ` | typing | Index of the norm-convergent derivative sequence. |
| Derivative error integrand: `x : ℝ` | typing | Evaluation point in the derivative L^p norm. |

## Source against note; note against Lean

The source is accurately identified as Theorem 8.12, printed p. 217, with the preceding definition of W_0^{1,p}. The note explicitly states finite endpoints and its Fidelity explicitly discloses the restriction from arbitrary intervals. Plan.md section 7's bounded-interval decision therefore applies. The closure formulation by a sequence is equivalent to norm closure in this metric space, and separate convergence of function and derivative norms is equivalent to convergence in their sum Sobolev norm. The finite-exponent restriction is the source's, not an omitted valid endpoint.

The declaration at `lean/AnalysisBase/Sobolev/IntervalCalculus.lean:648` has the same signature as the challenge. Both directions of the equivalence are present, the two boundary values belong to `u_tilde`, and the approximants have `tsupport` contained in the open interval. Each is genuinely C^1, so its ordinary derivative is the weak derivative used in the Sobolev norm. The limit is `𝓝 0` in ENNReal; because the errors are finite L^p norms, this is the usual convergence of nonnegative real norms.

## Dependencies, definitions, and adversarial checks

The sequence may depend on a,b,p,u,g and the selected representative, as the source permits; it is chosen once for both norm limits. No uniform rate or constants are asserted. The continuous representative is unique on the interval closure, so the truth of the left side and existence of a sequence do not depend on its arbitrary exterior values.

Definition-body check: PASS, the right side is the sequential norm closure of C_c^1(I), exactly the source definition. Carrier check: PASS, real-valued Sobolev functions on the bounded interval. Representative-independence check: PASS, a.e.-equal functions have equal norm errors, weak derivatives are determined a.e., and continuous representatives agreeing a.e. coincide on [a,b]. Characterization check: PASS, this is an iff with both endpoint values, not a one-way approximation consequence. Choice check: PASS; the statement supplies no chosen representative or junk endpoint convention.

Weak test integrals are integrable because p>=1, I has finite measure, and tests and their derivatives are bounded. Every norm is finite by `MemLp`, the compact smoothness of each test and its derivative, and closure under subtraction. Thus neither a nonintegrable integral's zero fallback nor an infinite norm's `.toReal` can create a false limit; `.toReal` is not used here. The derivative is not a fallback because each approximant is C^1.

Nonvacuity: on (0,1), u(x)=x(1-x), g(x)=1-2x, with its ordinary continuous representative, has zero trace and lies in the closure for every finite p. The constant u=1,g=0 satisfies the hypotheses but has nonzero boundary values, so the iff excludes it from the closure rather than becoming vacuous. The p=infinity extension would be false: u(x)=x(1-x) vanishes at both ends, while any C_c^1(0,1) approximant has derivative zero in a neighborhood of 0 and u' there approaches 1; its essential-supremum derivative error is at least 1. This independently confirms why the endpoint must be omitted.

All known traps are handled: compact support is explicitly inside the open domain; continuous trace values are not assigned to arbitrary representatives; no L^infinity dual identification, vector-valued claim or L^1 weak-subsequence argument is asserted.

Verdict: PASS
The equivalence, trace convention, support condition and finite-exponent range faithfully express the disclosed bounded-interval source case.

## Mechanical warnings and review boundary

`python3 tools/mfg.py coherence` was run read-only for the batch and printed no warning for this statement, including no nullary-`Prop` warning. Its unrelated nonzero exit concerns the existing out-of-date built book edition; no repair was made. Source, note, production signature and independent challenge were compared, without a rebuild or audit-recording command. No other system's comparison was read.
