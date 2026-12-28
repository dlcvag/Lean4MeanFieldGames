---
type: "theorem"
title: "Spectrum of a surjective complex linear isometry lies on the unit circle"
summary: "For a surjective norm-preserving continuous C-linear operator on a complex Banach space, every spectral value has modulus 1."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.spectrum_subset_sphere_of_unitary"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.SpectrumBasics"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ be a complex Banach space, let $T : E \to E$ be a surjective continuous $\mathbb{C}$-linear operator such that $\|T u\| = \|u\|$ for all $u \in E$, and let $I : E \to E$ denote the identity operator. Then
$$\{\mu \in \mathbb{C} : T - \mu I \text{ is not bijective}\} \subseteq \{\lambda \in \mathbb{C} : |\lambda| = 1\}.$$

## Why it matters

Unitary operators (and more generally invertible Banach-space isometries) have their entire spectrum confined to the unit circle $S^1$, contrasting sharply with non-surjective isometries whose spectrum fills the closed unit disc ([[Isometry-Spectrum-Closed-Disc]]).

## Proof idea

Since $\|T u\| = \|u\|$, we have $\|T\| \le 1$, so any spectral value $\mu$ satisfies $|\mu| \le 1$. Moreover, $T$ is injective and surjective, hence invertible in $\mathcal{L}(E)$ with $\|T^{-1}\| \le 1$; a Neumann-series perturbation around $0$ shows that $T - \mu I$ remains invertible whenever $|\mu| < 1$, forcing $|\mu| = 1$.

## Fidelity

Brezis (2011), Proposition 11.37, second assertion, printed p. 370 (using the definition of a unitary operator on printed p. 369 as a surjective linear isometry). Generalized from a complex Hilbert space to any complex Banach space `E`; when $E = \{0\}$ the left-hand side is empty and the inclusion holds trivially. The unit circle $S^1$ is `Metric.sphere (0 : ℂ) 1`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.SpectrumBasics`

**Lean:** `AnalysisBase.FunctionalAnalysis.spectrum_subset_sphere_of_unitary`, in `AnalysisBase.FunctionalAnalysis.SpectrumBasics`

```lean
AnalysisBase.FunctionalAnalysis.spectrum_subset_sphere_of_unitary.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E}
  (hT : ∀ (u : E), ‖T u‖ = ‖u‖) (hs : Function.Surjective ⇑T) :
  {μ | ¬Function.Bijective ⇑(T - μ • 1)} ⊆ Metric.sphere 0 1
```

**Proof record:** [[Unitary-Spectrum-On-Circle.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
