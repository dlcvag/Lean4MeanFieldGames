---
type: "theorem"
title: "Every law of the Wasserstein space is realized on a rich probability space"
summary: "On a rich probability space, every probability measure with finite second moment is the law of a square-integrable random variable."
tags: ["analysis", "probability", "optimal-transport", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Transport.IsRichSpace.exists_measurable_map_eq", "AnalysisBase.Transport.exists_memLp_lawOfFun_eq"]
challenge: "Challenges.AnalysisBase.Transport.RichSpace"
task: "TRANSPORT-RICH-SPACE-REALIZATION"
sources: []
authored_by: ["claude"]
---

## Statement

Let $(\Omega,P)$ be a rich probability space ([[Rich-Probability-Space]]). If $G$ is a standard Borel space and $\mu$ a Borel probability measure on $G$, there is a measurable $X:\Omega\to G$ with $P\circ X^{-1}=\mu$. If $E$ is a complete separable normed space and $\mu\in\mathcal P_2(E)$, the Borel probability measures on $E$ with finite second moment, there is $X\in L^2(P;E)$ with $\mathcal L(X)=\mu$, where $\mathcal L$ is the law of [[Law-Of-L2-Random-Variable]].

## Why it matters

So the law map from $L^2(P;E)$ to $\mathcal P_2(E)$ is onto, and a condition stated for all laws can be tested on random variables, as in the passage from Lions' derivative to $L^2$ derivatives. The distance is controlled by [[L2-Law-Wasserstein-Stability]].

## Proof idea

Mathlib gives a measurable map $f$ from $[0,1]$ with Lebesgue measure onto any standard Borel law; compose it with the uniform variable. The finite second moment of the law makes $X\in L^2$.

## Fidelity

No printed source states it as such; the quantile and Borel isomorphism construction is classical, so a project lemma. $E$ is a complete separable normed space, hence Polish, so $\mathcal P_2(E)$ is a metric space and every standard Borel hypothesis holds. The statement is not vacuous: $E=\mathbb R^d$ and $\Omega=[0,1]$ with Lebesgue measure satisfy all hypotheses.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Transport.RichSpace`

**Lean:** `AnalysisBase.Transport.IsRichSpace.exists_measurable_map_eq`, in `AnalysisBase.Transport.RichSpace`

```lean
AnalysisBase.Transport.IsRichSpace.exists_measurable_map_eq.{u_1, u_2} {Ω : Type u_1}
  [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} (hP : AnalysisBase.Transport.IsRichSpace P)
  {G : Type u_2} [MeasurableSpace G] [StandardBorelSpace G] (μ : MeasureTheory.Measure G)
  [MeasureTheory.IsProbabilityMeasure μ] : ∃ X, Measurable X ∧ MeasureTheory.Measure.map X P = μ
```

**Proof record:** [[Law-Realization-On-Rich-Space.proof]]

## Lean dependencies

- [[Law-Of-L2-Random-Variable]]
- [[Rich-Probability-Space]]
<!-- generated:end -->
