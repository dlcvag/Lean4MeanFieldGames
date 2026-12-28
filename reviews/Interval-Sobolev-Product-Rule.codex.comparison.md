# Interval-Sobolev-Product-Rule — fidelity comparison

Auditor: codex (OpenAI), 2026-11-23. Independent statement-fidelity audit under plan.md section 7. No other comparison was read.

## Source premises reconstructed first

This section was written from the original source before opening the note body, its Lean implementation, or its challenge. Citation checked: bibliography key `brezisFunctionalAnalysisSobolev2010` denotes H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), available at `literature/books/foundations/Brezis2011.pdf`. Chapter 8 section 8.2 begins on printed p. 202: I is a nonempty open interval, possibly unbounded; functions are real-valued Lebesgue-a.e. classes; W^{1,p} means u and a distributional derivative g lie in L^p, with the integration-by-parts identity for every C_c^1(I) test. The W^{1,p} norm is the sum of the two L^p norms (p. 203). Theorem 8.2 and Remark 5 identify a unique continuous representative on the closure; point values refer to it, never to arbitrary a.e. representatives.

Corollary 8.10, printed p. 215: for every interval I, every 1 <= p <= infinity, and every u,v in W^{1,p}(I), uv belongs to W^{1,p}(I), its weak derivative is u'v+uv', and for every x,y in the closure of I, integral_y^x u'v = u(x)v(x)-u(y)v(y)-integral_y^x uv'. Point values are of the continuous representatives, and products with weak derivatives are interpreted a.e. The statement has no extra boundedness hypothesis: the one-dimensional Sobolev embedding supplies bounded representatives. There are no existential constants in the conclusion. The source permits unbounded intervals as well.

## Binder and hypothesis inventory

Fixed real-scalar and Lebesgue-measure instances are standing source conventions, and `ENNReal` encodes the extended exponent range. No project-defined structures or bundles occur. Rows label repeated binders by their scope. Integration/lambda dummy variables merely select real points and carry no hidden hypotheses.

| Binder or hypothesis | Classification | Reason / source correspondence |
|---|---|---|
| `a : ℝ` | ruled | Finite left endpoint; plan.md section 7, bounded-interval decision of 22 November 2026; the Statement and Fidelity explicitly disclose the restriction. |
| `b : ℝ` | ruled | Finite right endpoint; plan.md section 7, bounded-interval decision of 22 November 2026. |
| `hab : a < b` | standing | Nonempty source interval. |
| `p : ℝ≥0∞` | source | Sobolev exponent. |
| `hp : 1 ≤ p` | source | The lower endpoint p=1 is included. |
| `u : ℝ → ℝ` | source | First Sobolev function. |
| `g : ℝ → ℝ` | source | Its weak derivative. |
| `v : ℝ → ℝ` | source | Second Sobolev function. |
| `h : ℝ → ℝ` | source | Its weak derivative. |
| `hu : MemLp u p ...` | source | u in L^p(I). |
| `hg : MemLp g p ...` | source | u' in L^p(I). |
| `hu_weak` | source | The weak derivative identity for u. |
| u derivative premise: `φ : ℝ → ℝ` | source | An arbitrary test function. |
| u derivative premise: `ContDiff ℝ 1 φ` | source | C^1 test regularity. |
| u derivative premise: `HasCompactSupport φ` | source | Compact support. |
| u derivative premise: `tsupport φ ⊆ Ioo a b` | source | Support is contained in the open interval, as C_c^1(I) requires. |
| `hv : MemLp v p ...` | source | v in L^p(I). |
| `hh : MemLp h p ...` | source | v' in L^p(I). |
| `hv_weak` | source | The weak derivative identity for v. |
| v derivative premise: `φ : ℝ → ℝ` | source | An arbitrary test function. |
| v derivative premise: `ContDiff ℝ 1 φ` | source | C^1 test regularity. |
| v derivative premise: `HasCompactSupport φ` | source | Compact support. |
| v derivative premise: `tsupport φ ⊆ Ioo a b` | source | Support is contained in the open interval, as C_c^1(I) requires. |
| Product derivative conclusion: `φ : ℝ → ℝ` | source | An arbitrary test function. |
| Product derivative conclusion: `ContDiff ℝ 1 φ` | source | C^1 test regularity. |
| Product derivative conclusion: `HasCompactSupport φ` | source | Compact support. |
| Product derivative conclusion: `tsupport φ ⊆ Ioo a b` | source | Support is contained in the open interval, as C_c^1(I) requires. |
| `u_tilde : ℝ → ℝ` | standing | Continuous representative, as Theorem 8.2 and Remark 5 prescribe. |
| `v_tilde : ℝ → ℝ` | standing | Continuous representative of the second function. |
| `ContinuousOn u_tilde (Icc a b)` | standing | The source representative is continuous up to the finite endpoints. |
| `u =ᵐ[volume.restrict (Ioo a b)] u_tilde` | standing | It represents the same L^p class. |
| `ContinuousOn v_tilde (Icc a b)` | standing | The second representative is continuous up to the endpoints. |
| `v =ᵐ[volume.restrict (Ioo a b)] v_tilde` | standing | It represents the same L^p class. |
| `x : ℝ` | source | Arbitrary upper integration endpoint. |
| `x ∈ Icc a b` | source | x belongs to the closure of the source interval. |
| `y : ℝ` | source | Arbitrary lower integration endpoint. |
| `y ∈ Icc a b` | source | y belongs to the closure of the source interval. |

## Source against note; note against Lean

Brezis Corollary 8.10, p. 215, covers all open intervals. The note's Statement uses finite real endpoints, its summary explicitly says bounded interval, and its Fidelity explicitly identifies this as a restriction. It therefore satisfies the bounded-interval stepping-stone ruling in plan.md section 7. It preserves p=1 and p=infinity, both product L^p conclusions, the weak derivative formula and integration by parts for all x,y in the closed interval. The source's convention of continuous representatives is explicit in the note.

The production signature at `lean/AnalysisBase/Sobolev/IntervalCalculus.lean:335` matches the challenge. The last conjunct is universal over any continuous representatives, not an existence assumption hidden in a bundle: such representatives exist by the preceding source theorem, and they are unique on [a,b]. `g*v+u*h` has the right factors, and the integration-by-parts formula has the right signs and ordering. It allows y>x by the oriented interval-integral convention and handles y=x by equality to zero. No classical differentiability of u or v is assumed.

## Dependencies, definitions, and adversarial checks

There are no existential constants or output witnesses. The product is fixed by u,v; its weak derivative is fixed by g,h,u,v up to a.e. equality. Boundary values are independent of the continuous representatives chosen, and are not allowed to depend on the test function.

Definition-body check: PASS, the inline L^p/weak-derivative clauses express W^{1,p}. Carrier check: PASS, real functions on R restricted to I; exterior values are irrelevant. Representative-independence check: PASS, pointwise multiplication preserves a.e. equality, and continuous representatives agreeing a.e. agree everywhere on [a,b] because I is dense there and has full support for Lebesgue measure. Characterization check: PASS, the entire product is asserted to be Sobolev, with its derivative and full integration formula. Choice check: PASS, no arbitrary choice or derivative fallback determines boundary values.

The integrals are not junk: u,g,v,h are individually L^1 on I; more importantly, u and v have bounded continuous representatives on the compact interval, so g*v and u*h are L^p and hence L^1. Mere L^p membership of the four functions alone would not give these product bounds; the weak-derivative hypotheses are what supply the bounded representatives. Test functions and derivatives are bounded, with genuine derivatives from C^1 regularity. All products in the test identities and every subinterval integral are integrable. There is no norm conversion or division by zero.

Nonvacuity: on (0,1), u(x)=x, v(x)=x^2, g=1, h=2x satisfy the assumptions for every exponent, and the formula reduces to the ordinary product rule and oriented integration by parts. The tests explicitly have `tsupport` inside the open interval, so compact support relative to the restricted measure is not being confused with C_c^1(I). No duality or vector-target assumption is involved; no weak compactness from L^1 boundedness is claimed. The only loss from the source is the acknowledged unbounded-interval case.

Verdict: PASS
The complete bounded-interval product rule and integration-by-parts conclusion agree with source, note and challenge, with the restriction explicitly disclosed.

## Mechanical warnings and review boundary

`python3 tools/mfg.py coherence` was run read-only for the batch and printed no warning for this statement, including no nullary-`Prop` warning. Its unrelated nonzero exit concerns the existing out-of-date built book edition; no repair was made. Source, note, production signature and independent challenge were compared, without a rebuild or audit-recording command. No other system's comparison was read.
