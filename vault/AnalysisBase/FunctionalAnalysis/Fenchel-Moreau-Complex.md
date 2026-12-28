---
type: "theorem"
title: "Complex Fenchel–Moreau theorem"
summary: "On a complex normed space E, every proper, real-convex, lower semicontinuous function φ : E → [-∞, +∞] equals its complex biconjugate φ** along the canonical inclusion of E into E**."
tags: ["analysis", "functional-analysis", "convexity", "complex"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.complex_fenchel_moreau"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.ComplexConvexDuality"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a complex normed space and let $\varphi : E \to [-\infty, +\infty]$ be a [[Proper-Function|proper function]] such that $\varphi$ is real-convex on its effective domain $\{x \in E : \varphi(x) < +\infty\}$ and lower semicontinuous on $E$. Then for every $x \in E$, the iterated [[Complex-Conjugate|complex Fenchel conjugate]] $\varphi^{**}$ evaluated at the canonical image $J(x) \in E^{**}$ of $x$ satisfies
$$
\varphi^{**}(J(x)) = \varphi(x).
$$

## Why it matters

This extends the Fenchel–Moreau biconjugation theorem from real to complex normed spaces, showing that proper, convex, lower semicontinuous functions on complex spaces are completely recovered from their complex dual affine minorants.

## Proof idea

View $E$ as a real normed space and identify its real strong dual $E_\mathbb{R}^*$ with its complex strong dual $E_\mathbb{C}^*$ via the isometric isomorphism $f \mapsto \operatorname{Re} \circ f$ (`StrongDual.extendRCLikeₗᵢ`). Under this identification, `complexConjugate φ` coincides with the real Fenchel conjugate of $\varphi$, and applying the real Fenchel–Moreau theorem (`AnalysisBase.Convex.fenchel_moreau`) yields $\varphi^{**}(J(x)) = \varphi(x)$.

## Fidelity

This formalizes Brezis (2011), Section 11.4, Proposition 11.25, printed p. 363. Brezis states the result for a complex Banach space $E$; Lean does not require completeness of $E$. Properness (`AnalysisBase.Convex.IsProper φ`) excludes both $\varphi \equiv +\infty$ and any value $-\infty$, matching Brezis's $\varphi : E \to (-\infty, +\infty]$, $\varphi \not\equiv +\infty$.

Vacuity check: the hypotheses are satisfiable (e.g., $E = \mathbb{C}$, $\varphi \equiv 0$). No derivatives, integrals, or divisions appear in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.ComplexConvexDuality`

**Lean:** `AnalysisBase.FunctionalAnalysis.complex_fenchel_moreau`, in `AnalysisBase.FunctionalAnalysis.ComplexConvexDuality`

```lean
AnalysisBase.FunctionalAnalysis.complex_fenchel_moreau.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] (φ : E → EReal) (hφ : AnalysisBase.Convex.IsProper φ)
  (hc : ConvexOn ℝ {x | φ x < ⊤} fun x => (φ x).toReal) (hl : LowerSemicontinuous φ) (x : E) :
  AnalysisBase.FunctionalAnalysis.complexConjugate
      (AnalysisBase.FunctionalAnalysis.complexConjugate φ)
      ((NormedSpace.inclusionInDoubleDual ℂ E) x) =
    φ x
```

**Proof record:** [[Fenchel-Moreau-Complex.proof]]

## Lean dependencies

- [[Complex-Conjugate]]
- [[Proper-Function]]
<!-- generated:end -->
