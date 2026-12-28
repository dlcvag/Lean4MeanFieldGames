# Interval-Sobolev-Duality-Characterization — fidelity comparison

Auditor: codex (OpenAI), 2026-11-23. Independent statement-fidelity audit under plan.md section 7. No other comparison was read.

## Source premises reconstructed first

This section was written from the original source before opening the note body, its Lean implementation, or its challenge. Citation checked: bibliography key `brezisFunctionalAnalysisSobolev2010` denotes H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), available at `literature/books/foundations/Brezis2011.pdf`. Chapter 8 section 8.2 begins on printed p. 202: I is a nonempty open interval, possibly unbounded; functions are real-valued Lebesgue-a.e. classes; W^{1,p} means u and a distributional derivative g lie in L^p, with the integration-by-parts identity for every C_c^1(I) test. The W^{1,p} norm is the sum of the two L^p norms (p. 203). Theorem 8.2 and Remark 5 identify a unique continuous representative on the closure; point values refer to it, never to arbitrary a.e. representatives.

Proposition 8.3, printed p. 206: for every exponent 1 < p <= infinity and every u in L^p(I), u belongs to W^{1,p}(I) if and only if there exists a finite constant C such that, for every phi in C_c^1(I), |integral_I u phi'| <= C ||phi||_{L^{p'}}. Here 1/p+1/p'=1 and p' is finite, including p=infinity, p'=1. C may depend on u, p and I, and C=||u'||_p works. The extension-by-density and Riesz-duality proof yields ||u'||_p <= any admissible nonnegative C. No existence of a weak derivative is a premise on the dual-bound side. Remark 8 explicitly excludes the converse at p=1: a jump function has bounded variation but no L^1 weak derivative.

## Binder and hypothesis inventory

The rows distinguish repeated quantifiers by the conjunct in which they occur. Fixed real scalar, topology and Lebesgue-measure instances are standing source conventions; `ENNReal` is only the encoding of the extended exponent interval. There are no project-defined structures or bundles in this statement. Integral/lambda dummy variables carry no extra premise.

| Binder or hypothesis | Classification | Reason / source correspondence |
|---|---|---|
| `a : ℝ` | ruled | Finite left endpoint: plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; bounded restriction is explicit in Statement and Fidelity. |
| `b : ℝ` | ruled | Finite right endpoint: plan.md section 7, bounded-interval decision of 22 November 2026. |
| `hab : a < b` | standing | The source interval is nonempty. |
| `p : ℝ≥0∞` | source | Exponent of u and its derivative. |
| `q : ℝ≥0∞` | source | The source conjugate exponent p'. |
| `hp : 1 < p` | source | Proposition 8.3 excludes p=1, includes infinity. |
| `[ENNReal.HolderConjugate p q]` | source | 1/p+1/q=1; in particular q<infinity. |
| `u : ℝ → ℝ` | source | Arbitrary representative of u in L^p(I); exterior values are immaterial. |
| `hu : MemLp u p (volume.restrict (Ioo a b))` | source | The source premise u in L^p(I). |
| Iff left: `∃ g : ℝ → ℝ` | source | Existence of a weak derivative. |
| Iff left: `MemLp g p ...` | source | Derivative belongs to L^p(I). |
| Iff left derivative identity: `φ : ℝ → ℝ` | source | Arbitrary test function, universally quantified. |
| Iff left derivative identity: `ContDiff ℝ 1 φ` | source | The C^1 test requirement. |
| Iff left derivative identity: `HasCompactSupport φ` | source | The compact-support test requirement. |
| Iff left derivative identity: `tsupport φ ⊆ Ioo a b` | source | Support is compactly contained in the open interval, exactly C_c^1(I). |
| Iff right: `∃ C : ℝ` | source | A finite functional-bound constant. |
| Iff right: `0 ≤ C` | source | A norm-bound constant can always be chosen nonnegative. |
| Iff right bound: `φ : ℝ → ℝ` | source | Arbitrary test function, universally quantified. |
| Iff right bound: `ContDiff ℝ 1 φ` | source | The C^1 test requirement. |
| Iff right bound: `HasCompactSupport φ` | source | The compact-support test requirement. |
| Iff right bound: `tsupport φ ⊆ Ioo a b` | source | Support is compactly contained in the open interval, exactly C_c^1(I). |
| Sharp forward: `∀ g : ℝ → ℝ` | source | Any weak derivative of u. |
| Sharp forward: `MemLp g p ...` | source | The derivative belongs to L^p. |
| Sharp forward: weak-derivative identity | source | The defining distributional identity for g. |
| Sharp forward derivative premise: `φ : ℝ → ℝ` | source | Arbitrary test function, universally quantified. |
| Sharp forward derivative premise: `ContDiff ℝ 1 φ` | source | The C^1 test requirement. |
| Sharp forward derivative premise: `HasCompactSupport φ` | source | The compact-support test requirement. |
| Sharp forward derivative premise: `tsupport φ ⊆ Ioo a b` | source | Support is compactly contained in the open interval, exactly C_c^1(I). |
| Sharp forward bound conclusion: `φ : ℝ → ℝ` | source | Arbitrary test function, universally quantified. |
| Sharp forward bound conclusion: `ContDiff ℝ 1 φ` | source | The C^1 test requirement. |
| Sharp forward bound conclusion: `HasCompactSupport φ` | source | The compact-support test requirement. |
| Sharp forward bound conclusion: `tsupport φ ⊆ Ioo a b` | source | Support is compactly contained in the open interval, exactly C_c^1(I). |
| Sharp converse: `∀ C : ℝ` | source | Any proposed bound, as in the norm-preserving representation proof on p. 206. |
| Sharp converse: `0 ≤ C` | source | Nonnegative bound. |
| Sharp converse: dual estimate for all tests | source | The premise (ii), with its specified constant. |
| Sharp converse bound premise: `φ : ℝ → ℝ` | source | Arbitrary test function, universally quantified. |
| Sharp converse bound premise: `ContDiff ℝ 1 φ` | source | The C^1 test requirement. |
| Sharp converse bound premise: `HasCompactSupport φ` | source | The compact-support test requirement. |
| Sharp converse bound premise: `tsupport φ ⊆ Ioo a b` | source | Support is compactly contained in the open interval, exactly C_c^1(I). |
| Sharp converse: `∃ g : ℝ → ℝ` | source | Riesz representer with the derivative sign convention. |
| Sharp converse: `MemLp g p ...` | source | L^p representer. |
| Sharp converse: `eLpNorm g p ... ≤ ENNReal.ofReal C` | source | Norm of the representer is at most the norm of the functional. |
| Sharp converse derivative conclusion: `φ : ℝ → ℝ` | source | Arbitrary test function, universally quantified. |
| Sharp converse derivative conclusion: `ContDiff ℝ 1 φ` | source | The C^1 test requirement. |
| Sharp converse derivative conclusion: `HasCompactSupport φ` | source | The compact-support test requirement. |
| Sharp converse derivative conclusion: `tsupport φ ⊆ Ioo a b` | source | Support is compactly contained in the open interval, exactly C_c^1(I). |

## Source against note; note against Lean

The note accurately cites Proposition 8.3, p. 206. Its Statement explicitly restricts I to a bounded interval and its Fidelity section explicitly says the source allows any open interval. This is the admitted bounded-interval stepping stone under plan.md section 7; it does not establish the source's unbounded cases. Both endpoints of the valid exponent range are retained: p=infinity gives q=1. The three conjuncts faithfully express existence iff a test bound, the forward bound for any weak derivative, and a representer bounded by any admissible C. The last is spelled out from the source's norm-preserving extension/Riesz argument, not a stronger claim about every unrelated function g.

The production signature at `lean/AnalysisBase/Sobolev/IntervalCharacterizations.lean:220` is identical to its challenge target. The norm in the bound is the norm of the test itself, not of its derivative. The minus sign in the weak identity agrees with the source definition; the source proof's representer must be negated, which changes no norm. Global C^1 tests supported in I are exactly the zero extensions of C_c^1(I). Interval integrals agree with the restricted-Lebesgue integrals because a<b and endpoints have measure zero.

## Dependencies, definitions, and adversarial checks

C may depend on u,p,I and is chosen before the test; the converse g may depend on u,p,I,C but is chosen before every test. The sharp forward constant depends only on the selected derivative's L^p norm. No test-dependent constant or derivative is allowed.

Definition-body check: PASS, the inline weak-derivative predicate is precisely distributional differentiation. Carrier check: PASS, real-valued representatives on R with all conditions restricted to I. Representative-independence check: PASS, all norm and integral conditions are invariant under a.e. equality. Characterization check: PASS, this is an equivalence, not just consistency with W^{1,p}. Choice check: PASS, no `Classical.choose` or fallback is in the public statement.

For junk values, `MemLp` ensures a.e. strong measurability and finite `eLpNorm`. Compact C^1 tests and their derivatives are bounded; on the finite-measure interval u and g are L^1, so all test products are integrable. `deriv φ` is genuine everywhere. Every `.toReal` is applied to a finite norm; `ofReal C` is legitimate because C>=0. No division by zero occurs.

The hypotheses are satisfiable: take I=(0,1), p=q=2, u(x)=x and g(x)=1 on I (arbitrary values outside), or the zero pair. Nonzero compactly supported tests exist. The critical p=1 exclusion is necessary: on (-1,1), u=1_(0,1) satisfies |integral u φ'|=|φ(0)|<=||φ||_infinity, but its derivative is a Dirac mass, not L^1. Thus the theorem does not assert the false (L^infinity)*=L^1 identification. No vector-valued duality or L^1 weak-subsequence claim is present. All hypotheses have standard mathematical meanings.

Verdict: PASS
The bounded-interval restriction is disclosed and authorized by the standing ruling; the equivalence, endpoint p=infinity, and sharp norm quantifiers match the source and the Lean target.

## Mechanical warnings and review boundary

`python3 tools/mfg.py coherence` was run read-only for this batch. It printed no warning for this statement and no nullary-`Prop` warning in its closure. Its unrelated nonzero exit reports the existing out-of-date built book edition; no file was changed by that check. The comparison checks the source text, note, production declaration and independent challenge; no rebuild or audit-recording command was run. No other system's comparison was read.
