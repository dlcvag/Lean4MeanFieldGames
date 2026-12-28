---
type: "theorem"
title: "Almost-everywhere integrability of the sections of a square-integrable kernel"
summary: "For a kernel K in L^2 of a product of sigma-finite spaces and any f in L^2, the function y -> K(x, y) f(y) is integrable for almost every x."
tags: ["analysis", "functional-analysis", "hilbert-spaces", "integral-operators", "project-lemma"]
aliases: ["Hilbert-Schmidt kernel sections are integrable"]
lean: ["AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator_integrable_ae"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.HilbertSchmidtKernel"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $(X, \mu)$ and $(Y, \nu)$ be $\sigma$-finite measure spaces, let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, let $K : X \times Y \to \mathbb{K}$ satisfy $K \in L^2(X \times Y, \mu \times \nu)$, and let $f \in L^2(Y, \nu; \mathbb{K})$. Then for $\mu$-almost every $x \in X$ the function $y \mapsto K(x, y) f(y)$ is $\nu$-integrable on $Y$.

## Why it matters

This is what makes the formula $(Tf)(x) = \int_Y K(x, y) f(y) \, d\nu(y)$ of the [[Hilbert-Schmidt-Integral-Operator]] meaningful: for almost every $x$ the integral is a genuine Lebesgue integral and not the value $0$ that is assigned to a non-integrable integrand.

## Proof idea

By the Fubini–Tonelli theorem on the $\sigma$-finite product space, the section $y \mapsto K(x, y)$ belongs to $L^2(\nu)$ for $\mu$-almost every $x$. For such $x$ the Cauchy–Schwarz inequality shows that the product of two functions in $L^2(\nu)$, namely the section and $f$, is $\nu$-integrable.

## Fidelity

This is a companion result of the [[Hilbert-Schmidt-Integral-Operator]] with no separate statement in a source we have checked, so no source is listed. Merging it into that note, whose Statement already asserts this integrability, would be the better long-term shape. The function $f$ is a class in $L^2(\nu)$, and the statement is about an arbitrary representative `(f : Y → 𝕜)`; the property holds for every representative, since changing $f$ on a $\nu$-null set changes the integrand on a $\nu$-null set and does not affect integrability.

Vacuity check: the hypotheses are satisfied, for example, by $K = 0$, by any bounded kernel on a pair of finite measure spaces, and by any kernel in $L^2$ of a product of $\sigma$-finite spaces. The conclusion is the predicate `Integrable`, not an integral, so no default value of an integral makes it hold trivially, and it is a property of the integrand for almost every $x$, not a property of a set that could be a null set for a trivial reason. The $\sigma$-finiteness of $\mu$ and $\nu$ is required by the Fubini–Tonelli theorem and is assumed, not derived. No project-specific definition enters the statement.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.HilbertSchmidtKernel`

**Lean:** `AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator_integrable_ae`, in `AnalysisBase.FunctionalAnalysis.HilbertSchmidtKernel`

```lean
AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator_integrable_ae.{u_1, u_2, u_3} {X : Type u_1}
  {Y : Type u_2} {𝕜 : Type u_3} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
  (μ : MeasureTheory.Measure X) (ν : MeasureTheory.Measure Y) [MeasureTheory.SigmaFinite μ]
  [MeasureTheory.SigmaFinite ν] (K : X × Y → 𝕜) (hK : MeasureTheory.MemLp K 2 (μ.prod ν))
  (f : ↥(MeasureTheory.Lp 𝕜 2 ν)) :
  ∀ᵐ (x : X) ∂μ, MeasureTheory.Integrable (fun y => K (x, y) * ↑↑f y) ν
```

**Proof record:** [[Hilbert-Schmidt-Kernel-Sections-Integrable.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
