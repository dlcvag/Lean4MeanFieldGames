---
type: "theorem"
title: "Polynomial spectral mapping theorem over C"
summary: "For a continuous linear operator T on a complex Banach space and any complex polynomial Q, the spectrum of Q(T) is the image under Q of the spectrum of T."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.spectrum_aeval_eq"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SpectrumBasics"
sources: ["brezisFunctionalAnalysisSobolev2010"]
restates_mathlib: "spectrum.map_polynomial_aeval"
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ be a complex Banach space, let $T : E \to E$ be a continuous $\mathbb{C}$-linear operator, and let $Q \in \mathbb{C}[X]$ be a polynomial with complex coefficients. Let $I : E \to E$ denote the identity operator. Then
$$\{\mu \in \mathbb{C} : Q(T) - \mu I \text{ is not bijective}\} = \{Q(t) : t \in \mathbb{C} \text{ and } T - t I \text{ is not bijective}\}.$$

## Why it matters

Polynomial spectral mapping propagates spectral bounds and invertibility from $T$ to polynomial operators $Q(T)$, forming the algebraic starting point for functional calculi on complex Banach spaces.

## Proof idea

By the open mapping theorem on the complex Banach space $E$, non-bijectivity of $S - \mu I$ is equivalent to $\mu$ belonging to the Banach-algebra spectrum of $S$ in $\mathcal{L}(E)$. When $E$ is nontrivial, `spectrum.map_polynomial_aeval` over the algebraically closed field $\mathbb{C}$ gives $\sigma(Q(T)) = Q(\sigma(T))$ (including constant polynomials because $\sigma(T) \neq \emptyset$ by Gelfand--Mazur); when $E = \{0\}$, every operator is bijective and both sets are empty.

## Fidelity

Brezis (2011), Proposition 11.32, equation (22), printed p. 367. Unlike the eigenvalue identity in equation (21) ([[Spectral-Mapping-Eigenvalues]]), no degree condition on $Q$ is required here: when $E$ is nontrivial, $\sigma(T)$ is nonempty so $Q(\sigma(T)) = \{c\} = \sigma(c I)$ for $Q = c$, while when $E = \{0\}$ both sides are $\emptyset$. The spectrum is spelled out directly via non-bijectivity of $S - \mu I$, matching Brezis's definition, and Polynomial evaluation is `Polynomial.aeval T Q`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SpectrumBasics`

**Lean:** `AnalysisBase.FunctionalAnalysis.spectrum_aeval_eq`, in `AnalysisBase.FunctionalAnalysis.SpectrumBasics`

```lean
AnalysisBase.FunctionalAnalysis.spectrum_aeval_eq.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) (Q : Polynomial ℂ) :
  {μ | ¬Function.Bijective ⇑((Polynomial.aeval T) Q - μ • 1)} =
    (fun t => Polynomial.eval t Q) '' {t | ¬Function.Bijective ⇑(T - t • 1)}
```

**Proof record:** [[Spectral-Mapping-Spectrum.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
