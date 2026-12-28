# Line-Convolution-Weak-Derivative — fidelity comparison

Auditor: codex (OpenAI), 2026-11-23. Independent statement-fidelity audit under plan.md section 7. No other comparison was read.

## Source premises reconstructed first

This section was written from the original source before opening the note body, its Lean implementation, or its challenge. Citation checked: bibliography key `brezisFunctionalAnalysisSobolev2010` denotes H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), available at `literature/books/foundations/Brezis2011.pdf`. Chapter 8 section 8.2 begins on printed p. 202: I is a nonempty open interval, possibly unbounded; functions are real-valued Lebesgue-a.e. classes; W^{1,p} means u and a distributional derivative g lie in L^p, with the integration-by-parts identity for every C_c^1(I) test. The W^{1,p} norm is the sum of the two L^p norms (p. 203). Theorem 8.2 and Remark 5 identify a unique continuous representative on the closure; point values refer to it, never to arbitrary a.e. representatives.

Lemma 8.4, printed pp. 211-212: for every 1 <= p <= infinity, every rho in L^1(R), and every v in W^{1,p}(R), rho*v belongs to W^{1,p}(R) and its weak derivative equals rho*v'. Convolution is (rho*v)(x)=integral_R rho(y)v(x-y)dy, defined a.e.; any exceptional-point convention is immaterial. No compact-support, positivity, normalization or smoothness of rho is assumed. The first stage of the source proof assumes compact support, then explicitly removes it by L^1 approximation and Young's inequality. There are no new existential witnesses or constants except the weak derivative already determined by convolution.

## Binder and hypothesis inventory

The rows distinguish repeated quantifiers by the conjunct in which they occur. Fixed real scalar, topology and Lebesgue-measure instances are standing source conventions; `ENNReal` is only the encoding of the extended exponent interval. There are no project-defined structures or bundles in this statement. Integral/lambda dummy variables carry no extra premise.

| Binder or hypothesis | Classification | Reason / source correspondence |
|---|---|---|
| `p : ℝ≥0∞` | source | Sobolev exponent. |
| `hp : 1 ≤ p` | source | Full range 1<=p<=infinity. |
| `ρ : ℝ → ℝ` | source | Arbitrary convolution kernel. |
| `v : ℝ → ℝ` | source | Arbitrary Sobolev function representative. |
| `g : ℝ → ℝ` | source | Arbitrary weak derivative representative. |
| `hρ : MemLp ρ 1 volume` | source | The source L^1 kernel assumption. |
| `hv : MemLp v p volume` | source | v belongs to L^p. |
| `hg : MemLp g p volume` | source | v' belongs to L^p. |
| `hweak` | source | Distributional derivative identity defining W^{1,p}. |
| Weak-derivative premise: `φ : ℝ → ℝ` | source | Arbitrary test function, universally quantified. |
| Weak-derivative premise: `ContDiff ℝ 1 φ` | source | The C^1 test requirement. |
| Weak-derivative premise: `HasCompactSupport φ` | source | The compact-support test requirement. |
| First a.e. conclusion: `x : ℝ` | source | Convolution is defined almost everywhere. |
| Second a.e. conclusion: `x : ℝ` | source | The derivative convolution is defined almost everywhere. |
| Convolution derivative conclusion: `φ : ℝ → ℝ` | source | Arbitrary test function, universally quantified. |
| Convolution derivative conclusion: `ContDiff ℝ 1 φ` | source | The C^1 test requirement. |
| Convolution derivative conclusion: `HasCompactSupport φ` | source | The compact-support test requirement. |

## Source against note; note against Lean

The note is an exact statement of Brezis Lemma 8.4, p. 211, including p=1 and p=infinity. Its explicit assertions of almost-everywhere existence make the source's ordinary convolution meaning visible. The original source removes the temporary compact-support assumption on rho on p. 212; no such assumption survives in either note or target. No normalization, positivity or smoothness of rho is smuggled in.

The production target at `lean/AnalysisBase/Sobolev/IntervalCharacterizations.lean:353` matches the independent challenge. `ContinuousLinearMap.lsmul ℝ ℝ` is real multiplication, so the convolution is integral rho(y)v(x-y)dy in the source orientation. All five conjuncts are present: existence a.e. for both convolutions, L^p membership for both, and the weak derivative formula against all compact C^1 tests. The equality is an equality of weak derivatives/a.e. classes, never a claim of classical differentiability everywhere.

## Dependencies, definitions, and adversarial checks

There is no unspecified constant or selected existential witness in the conclusion. The output is determined by rho,v,g up to the same a.e. conventions as the source. For completeness, Young's inequality gives each output norm at most ||rho||_1 times the respective input norm, uniformly in the test.

Definition-body check: PASS. The Mathlib definition `ConvolutionExistsAt` is integrability of y↦rho(y)v(x-y); `convolution` is that integral. Carrier check: PASS, real scalar functions on R with Lebesgue measure. Representative-independence check: PASS, changing input representatives on null sets does not change the convolutions a.e.; translation preserves Lebesgue null sets. Characterization check: PASS, the inline weak-derivative identity and L^p conditions are exactly W^{1,p}. Choice check: PASS; the integral is totalized, but integrability is asserted a.e., so its exceptional-point fallback cannot replace the mathematical convolution. No project-defined bundle is used.

Every hypothesis/conclusion test integral is genuinely integrable: an L^p function, p>=1, times a continuous compactly supported test (or its continuous compactly supported derivative) is L^1 by local Hölder. Young supplies L^p membership and actual a.e. existence of both convolution integrands; the Fubini interchange is justified by applying Young to the absolute values. `deriv φ` cannot be a nondifferentiability fallback because φ is C^1. There are no `.toReal` singularities or reciprocal parameters.

Nonvacuity: rho=1_[0,1] is a nonzero L^1 kernel; v(x)=exp(-x^2), g(x)=-2x exp(-x^2) meet every exponent in the asserted range. The zero inputs also witness consistency. The support-in-open-domain trap is absent because the domain is all R; compact support is exactly C_c^1(R). The scalar-duality, vector-target and L^1-weak-compactness traps are not invoked. This is the full source result, not a weak target.

Verdict: PASS
The source range, kernel assumptions, a.e. meaning and full weak derivative conclusion are preserved.

## Mechanical warnings and review boundary

`python3 tools/mfg.py coherence` was run read-only for this batch. It printed no warning for this statement and no nullary-`Prop` warning in its closure. Its unrelated nonzero exit reports the existing out-of-date built book edition; no file was changed by that check. The comparison checks the source text, note, production declaration and independent challenge; no rebuild or audit-recording command was run. No other system's comparison was read.
