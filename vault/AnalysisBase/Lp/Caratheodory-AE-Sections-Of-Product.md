---
type: "theorem"
title: "Sections of a function measurable for a product measure"
summary: "A function almost-everywhere measurable for a product measure, and almost-everywhere continuous on a set in its second variable, has almost-everywhere measurable sections at the points of the set the second measure charges."
tags: ["analysis", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.aemeasurable_section_of_aemeasurable_prod"]
challenge: "Challenges.AnalysisBase.Lp.CaratheodoryVersion"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $(X,\mu)$ and $(S,\nu)$ be measure spaces with $\mu$ and $\nu$ $s$-finite, where $S$ is also a Fréchet–Urysohn topological space (closure is sequential closure, as in every first-countable space). Let $\beta$ be a pseudo-metrizable space with its Borel $\sigma$-algebra, let $K\subseteq S$, and let $f:X\times S\to\beta$. Suppose that:

- $f$ is almost-everywhere measurable for the product measure $\mu\otimes\nu$, that is, equal $\mu\otimes\nu$-almost everywhere to a measurable function;
- for $\mu$-almost every $x$, the map $s\mapsto f(x,s)$ is continuous on $K$.

Let $s\in K$ be a point such that $\nu(U\cap K)>0$ for every neighbourhood $U$ of $s$. Then the section $x\mapsto f(x,s)$ is $\mu$-almost-everywhere measurable.

## Why it matters

It shows that a hypothesis of Carathéodory type, measurable sections and continuity in the second variable, is implied by joint measurability for the completed product measure together with the same continuity. The paper package `GomesUcer2026` uses it to show that its hypothesis on the Hamiltonian covers both readings of the paper's "measurable" (`Papers.GomesUcer2026.aemeasurable_H_of_aemeasurable_prod`, with $K=\mathbb R^d\times[0,\infty)$ and $\nu$ Lebesgue measure restricted to $K$). With [[Caratheodory-Measurable-Version]], the two conditions are equivalent up to versions.

## Proof idea

Let $F$ be a measurable function equal to $f$ for $\mu\otimes\nu$-almost every point, and $E$ a measurable null set outside which they agree. By Tonelli, for $\nu$-almost every $t$ the section $\{x:(x,t)\in E\}$ is $\mu$-null, so $f(\cdot,t)=F(\cdot,t)$ almost everywhere and $f(\cdot,t)$ is almost-everywhere measurable. These good $t$ meet $U\cap K$ for every neighbourhood $U$ of $s$, since $\nu(U\cap K)>0$, so there is a sequence of good $t_n\in K$ with $t_n\to s$. For $\mu$-almost every $x$, continuity on $K$ gives $f(x,t_n)\to f(x,s)$, and an almost-everywhere limit of almost-everywhere measurable functions is almost-everywhere measurable.

## Fidelity

No source passage is cited: this is the standard Fubini argument, proved here as a supporting lemma for [[Caratheodory-Measurable-Version]] and for the hypothesis on the Hamiltonian in the paper package `GomesUcer2026`. The hypothesis on $s$ excludes points near which $K$ is $\nu$-null, where the conclusion can fail. The $s$-finiteness of $\mu$ and $\nu$ is what Tonelli's theorem needs.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.CaratheodoryVersion`

**Lean:** `AnalysisBase.Lp.aemeasurable_section_of_aemeasurable_prod`, in `AnalysisBase.Lp.CaratheodoryVersion`

```lean
AnalysisBase.Lp.aemeasurable_section_of_aemeasurable_prod.{u_1, u_2, u_3} {X : Type u_1}
  {S : Type u_2} {β : Type u_3} [MeasurableSpace X] [TopologicalSpace β]
  [TopologicalSpace.PseudoMetrizableSpace β] [MeasurableSpace β] [BorelSpace β] [TopologicalSpace S]
  [FrechetUrysohnSpace S] [MeasurableSpace S] {μ : MeasureTheory.Measure X}
  {ν : MeasureTheory.Measure S} [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] {K : Set S}
  {f : X → S → β} (hf : AEMeasurable (Function.uncurry f) (μ.prod ν))
  (hcont : ∀ᵐ (x : X) ∂μ, ContinuousOn (f x) K) {s : S} (hs : s ∈ K)
  (hK : ∀ U ∈ nhds s, ν (U ∩ K) ≠ 0) : AEMeasurable (fun x => f x s) μ
```

**Proof record:** [[Caratheodory-AE-Sections-Of-Product.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
