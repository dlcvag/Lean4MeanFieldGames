---
type: "theorem"
title: "Measurable version of a Carathéodory function"
summary: "A function with almost-everywhere measurable sections and almost-everywhere continuous in its second variable agrees with a jointly measurable function off one null set."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.exists_measurable_ae_eq_of_caratheodory"]
challenge: "Challenges.AnalysisBase.Lp.CaratheodoryVersion"
task: ""
sources: ["Ekeland"]
authored_by: ["claude"]
---

## Statement

Let $(X,\mathcal M,\mu)$ be a measure space, let $S$ be a separable metrizable space with a $\sigma$-algebra containing its open sets, and let $\beta$ be a pseudo-metrizable space with its Borel $\sigma$-algebra and a distinguished point $0$. Let $f:X\times S\to\beta$, and suppose that:

- for every $s\in S$, the section $x\mapsto f(x,s)$ is $\mu$-almost-everywhere measurable, that is, equal $\mu$-almost everywhere to a measurable function;
- for $\mu$-almost every $x$, the map $s\mapsto f(x,s)$ is continuous on $S$.

Then there is a function $g:X\times S\to\beta$, measurable for the product $\sigma$-algebra on $X\times S$, such that for $\mu$-almost every $x$, $g(x,s)=f(x,s)$ for every $s\in S$.

## Why it matters

A Carathéodory function need not be jointly measurable: changing it on a non-measurable subset of a null set of base points keeps both hypotheses. This theorem replaces it by a jointly measurable version that is the same function of $s$ at almost every base point, so every almost-everywhere statement about $f$, including those that substitute measurable functions $u(x)$ for $s$, can be proved for $g$. The paper package `GomesUcer2026` uses it to work with a Hamiltonian that is only Lebesgue measurable in $(t,x)$ (`Papers.GomesUcer2026.exists_measurable_version_H`).

## Proof idea

Choose a countable dense set $D\subseteq S$, and for each $s\in D$ a measurable function $f_s$ equal to $f(\cdot,s)$ almost everywhere. The base points where $f(x,\cdot)$ is not continuous, or where $f(x,s)\ne f_s(x)$ for some $s\in D$, form a null set, contained in a measurable null set $N$. Put $g(x,s)=0$ for $x\in N$ and $g(x,s)=f(x,s)$ otherwise. For a fixed $s$, take $s_n\in D$ with $s_n\to s$: the functions $x\mapsto g(x,s_n)$ are measurable, since they are $f_{s_n}$ off $N$ and $0$ on $N$, and they converge pointwise to $x\mapsto g(x,s)$ by continuity, so $g(\cdot,s)$ is measurable. Each $g(x,\cdot)$ is continuous, so $g$ is jointly measurable by Mathlib's `measurable_uncurry_of_continuous_of_measurable`.

## Fidelity

Related source: Ekeland–Temam, *Convex Analysis and Variational Problems*, Chapter VIII, §1. Definition 1.1 (printed p. 232) calls an integrand normal when, among other things, it agrees with a jointly Borel function outside a null set of base points, and Proposition 1.1 (printed p. 234) says that a Carathéodory function is a normal integrand. The theorem here is that agreement for Carathéodory functions, without the lower semicontinuity part of normality.

Differences from the source. The source's base is an open subset of $\mathbb R^n$ with Lebesgue measure, the parameter set is a Borel subset of $\mathbb R^p$, values are extended reals, and sections are Lebesgue measurable. Here the base is any measure space, with no finiteness, the parameter space is any separable metrizable space, values lie in any pseudo-metrizable Borel space with a point $0$, and sections are only almost-everywhere measurable, which for Lebesgue measure is Lebesgue measurability. The version is measurable for the product of the given $\sigma$-algebras on $X$ and $S$. The point $0$ is only the value of $g$ on the exceptional set. There is no other difference.

## References

- [@Ekeland, Proposition 1.1, p. 234] variant: the book shows a Carathéodory function on Omega x B (Omega open in R^n with Lebesgue measure, B Borel in R^p, extended-real values) is a normal integrand, whose proof modifies it on a null set to a jointly Borel function, which is the content of ours. Ours drops the lower semicontinuity part and works on any measure space with separable metrizable parameter space, pseudo-metrizable target and only a.e. measurable sections; the conclusion is a jointly measurable g equal to f at a.e. base point for all s. Anchor: "is a normal integrand".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.CaratheodoryVersion`

**Lean:** `AnalysisBase.Lp.exists_measurable_ae_eq_of_caratheodory`, in `AnalysisBase.Lp.CaratheodoryVersion`

```lean
AnalysisBase.Lp.exists_measurable_ae_eq_of_caratheodory.{u_1, u_2, u_3} {X : Type u_1}
  {S : Type u_2} {β : Type u_3} [MeasurableSpace X] [TopologicalSpace β]
  [TopologicalSpace.PseudoMetrizableSpace β] [MeasurableSpace β] [BorelSpace β] [TopologicalSpace S]
  [TopologicalSpace.MetrizableSpace S] [SecondCountableTopology S] [MeasurableSpace S]
  [OpensMeasurableSpace S] [Zero β] {μ : MeasureTheory.Measure X} {f : X → S → β}
  (hmeas : ∀ (s : S), AEMeasurable (fun x => f x s) μ) (hcont : ∀ᵐ (x : X) ∂μ, Continuous (f x)) :
  ∃ g, Measurable (Function.uncurry g) ∧ ∀ᵐ (x : X) ∂μ, g x = f x
```

**Proof record:** [[Caratheodory-Measurable-Version.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
