---
type: "definition"
title: "Complex Fenchel conjugate"
summary: "The Fenchel conjugate φ*(f) = sup_{x ∈ E} (Re⟨f, x⟩ - φ(x)) of an extended real-valued function φ : E → [-∞, +∞] on a complex normed space E."
tags: ["analysis", "functional-analysis", "convexity", "complex"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.complexConjugate"]
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a complex normed space and let $\varphi : E \to [-\infty, +\infty]$. The **complex Fenchel conjugate** of $\varphi$ is the function $\varphi^* : E^* \to [-\infty, +\infty]$ defined on the complex strong dual $E^*$ by
$$
\varphi^*(f) := \sup_{x \in E} \bigl(\operatorname{Re}\langle f, x \rangle - \varphi(x)\bigr).
$$

## Why it matters

This adapts Fenchel–Legendre duality to complex Banach and normed spaces by pairing through the real part $\operatorname{Re}\langle f, x \rangle$, enabling [[Fenchel-Moreau-Complex]].

## Fidelity

This formalizes Brezis (2011), Section 11.4, printed p. 363. Brezis writes $\varphi : E \to (-\infty, +\infty]$ and assumes $\varphi \not\equiv +\infty$; Lean defines `complexConjugate` for any `φ : E → EReal`, with properness enforced in [[Fenchel-Moreau-Complex]].

Vacuity check: total definition using `⨆` in the complete lattice `EReal`; no derivatives, integrals, or divisions appear.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.FunctionalAnalysis.complexConjugate`, in `AnalysisBase.Spec.FunctionalAnalysis.ComplexConjugate`

```lean
AnalysisBase.FunctionalAnalysis.complexConjugate.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] (φ : E → EReal) (f : StrongDual ℂ E) : EReal
```

## Lean dependencies

None with notes.
<!-- generated:end -->
