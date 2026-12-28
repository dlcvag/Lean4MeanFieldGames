---
type: "theorem"
title: "Reflexivity of Lp on sigma-finite measure spaces"
summary: "On a sigma-finite measure space, Lp is reflexive for 1 < p < infinity."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.reflexive_lp_of_sigmaFinite"]
challenge: "Challenges.AnalysisBase.Lp.DualitySigmaFinite"
task: "DUALITY-SIGMA-REFLEXIVE"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

A real normed space $X$ is reflexive if the canonical map from $X$ into its bidual is surjective. Let $(\Omega, \mu)$ be a $\sigma$-finite measure space, and let $1 < p < \infty$. Then the real space $L^p(\mu)$ is reflexive.

## Why it matters

It extends [[Lp-Reflexive]] to infinite measure, such as $\mathbb{R}^d$.

## Proof idea

Apply [[Lp-Duality-Sigma-Finite]] twice, once for each exponent.

## Fidelity

Brezis (2011), Theorem 4.10, printed p. 95, by uniform convexity in his standing $\sigma$-finite setting. The route here is duality. Reflexivity is stated as surjectivity onto the bidual, since Mathlib has no predicate for it. The theorem fails at $p = \infty$ (Brezis 2011, §4.3, Theorem 4.10, printed p. 95, and §4.3.C, printed pp. 101–102): for instance, $L^\infty([0, 1])$ and $L^\infty(\mathbb{R}^d)$ are not reflexive because their predual $L^1$ is not reflexive and $(L^\infty)^*$ strictly contains $L^1$.

## References

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.10, p. 95] exact: reflexivity is stated as surjectivity onto the bidual, for real L^p on a σ-finite measure space, 1 < p < ∞; the book proves it via Clarkson's inequalities and uniform convexity, ours by duality. Anchor: "reflexive for any p".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.DualitySigmaFinite`

**Lean:** `AnalysisBase.Lp.reflexive_lp_of_sigmaFinite`, in `AnalysisBase.Lp.DualitySigmaFinite`

```lean
AnalysisBase.Lp.reflexive_lp_of_sigmaFinite.{u_1} {α : Type u_1} {x✝ : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} [MeasureTheory.SigmaFinite μ] {p : ENNReal} [Fact (1 ≤ p)]
  (hp : 1 < p) (hp_top : p ≠ ⊤) :
  Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ ↥(MeasureTheory.Lp ℝ p μ))
```

**Proof record:** [[Lp-Reflexive-Sigma-Finite.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
