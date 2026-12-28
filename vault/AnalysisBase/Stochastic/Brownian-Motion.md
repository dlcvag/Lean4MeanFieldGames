---
type: "definition"
title: "Brownian motion in n dimensions"
summary: "An n-dimensional (pre-)Brownian motion started at x: the coordinates of B − x are independent real (pre-)Brownian motions, with almost surely continuous paths for a Brownian motion."
tags: ["analysis", "stochastic", "brownian-motion", "oksendal"]
aliases: ["Brownian motion", "n-dimensional Brownian motion", "Oksendal Definition 2.2.1"]
lean: ["AnalysisBase.Stochastic.IsPreBrownianMotion", "AnalysisBase.Stochastic.IsPreBrownianMotion.mk", "AnalysisBase.Stochastic.IsPreBrownianMotion.isPreBrownianReal_coord", "AnalysisBase.Stochastic.IsPreBrownianMotion.iIndepFun_coord", "AnalysisBase.Stochastic.IsBrownianMotion", "AnalysisBase.Stochastic.IsBrownianMotion.mk", "AnalysisBase.Stochastic.IsBrownianMotion.toIsPreBrownianMotion", "AnalysisBase.Stochastic.IsBrownianMotion.cont"]
task: ""
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space, $n\in\mathbb N$, $x\in\mathbb R^n$, and let $B=(B_t)_{t\ge0}$ be a family of functions $B_t:\Omega\to\mathbb R^n$, with values in Euclidean $\mathbb R^n$, indexed by $t\in[0,\infty)$. The functions $B_t$ are not assumed measurable.

$B$ is an $n$-dimensional *pre-Brownian motion started at $x$* under $P$ when

1. for each coordinate $i$, the real process $t\mapsto B_t^{(i)}-x_i$ is a real pre-Brownian motion: for every finite set of times, the vector of its values at those times is almost everywhere equal to a measurable function, and its law is that of the real Brownian motion started at $0$, the centred Gaussian law with covariance $\min(s,t)$; and
2. the $n$ coordinate processes $\omega\mapsto(t\mapsto B_t^{(i)}(\omega))$, as maps into $\mathbb R^{[0,\infty)}$ with its product $\sigma$-algebra, are independent: the $\sigma$-algebras they generate on $\Omega$ are independent under $P$.

$B$ is an $n$-dimensional *Brownian motion started at $x$* when, in addition, the path $t\mapsto B_t(\omega)$ is continuous for $P$-almost every $\omega$.

Independence forces $P$ to be a probability measure, and $B_0=x$ almost surely: see [[Brownian-Motion-Start]].

So each $B_t$ is almost everywhere equal to a random variable, and need not be one: neither condition asks that $B_t$ be $\mathcal F$-measurable. When $(\Omega,\mathcal F,P)$ is complete, as in the source, the two are the same, and $B$ is a stochastic process in the usual sense.

## Why it matters

Brownian motion is the driving noise of Øksendal's book: the Itô integral of Chapter 3, the Itô formula of Chapter 4 and the stochastic differential equations of Chapter 5 are all built on it.

## Behaviour

`AnalysisBase.Stochastic.IsPreBrownianMotion.isProbabilityMeasure` and `AnalysisBase.Stochastic.IsPreBrownianMotion.ae_eq_start` in `AnalysisBase.Stochastic.BrownianMotion` prove that $P$ is a probability measure and that $P(B_0=x)=1$, the observation in Øksendal's Definition 2.2.1. Both apply to a Brownian motion through `IsBrownianMotion.toIsPreBrownianMotion`.

The definitions are satisfiable in every dimension: [[Brownian-Motion-Existence]] (`AnalysisBase.Stochastic.exists_isBrownianMotion`) builds, for every $n$ and $x$, an $n$-dimensional Brownian motion started at $x$ with every path continuous, following Øksendal's construction with Kolmogorov's extension and continuity theorems (Theorems 2.1.5 and 2.2.3), used on countable sets of times. Mathlib and TauCeti have no such existence theorem at the pinned version.

## Fidelity

Øksendal (6th edition), Section 2.2, printed pp. 12–15: Definition 2.2.1 calls $B$ a (version of) Brownian motion started at $x$ when its finite-dimensional distributions are given by (2.2.1)–(2.2.2), products of heat kernels $p(t,x,y)=(2\pi t)^{-n/2}e^{-|x-y|^2/2t}$, and observes $P^x(B_0=x)=1$. On pp. 14–15 he shows with Kolmogorov's continuity theorem that a continuous version exists, and "from now on" assumes $B$ is such a version. He then notes (2.2.15): the coordinates of an $n$-dimensional Brownian motion are independent 1-dimensional Brownian motions.

Differences, all deliberate:

- The definitions take the coordinate form (2.2.15), as the work list in `handoffs/OKSENDAL.md` prescribes, rather than the joint laws (2.2.2). The two are equivalent, since the heat kernel in $\mathbb R^n$ is the product of $n$ one-dimensional heat kernels, but the equivalence is a theorem, not part of the definition. The direction from the coordinate form to (2.2.2) is proved in [[Brownian-Motion-Finite-Dimensional-Laws]], and the converse, for a process with measurable values that is at $x$ at time $0$ almost surely, in [[Brownian-Motion-Coordinates]].
- Øksendal writes the starting point into the measure, $P^x$; here the process and the measure are fixed and $x$ is a parameter of the predicate. Translating $B$ by $x$ moves between the two.
- `IsPreBrownianMotion` is Definition 2.2.1 itself (laws only); `IsBrownianMotion` adds continuous paths, the convention Øksendal adopts on p. 15. Continuity is asked of the $\mathbb R^n$-valued path, which is equivalent to continuity of each coordinate.
- Measurability. Øksendal works on a complete probability space (Section 2.1, pp. 8–9), and his random variables are measurable (Definition 2.1.4). Here $(\Omega,\mathcal F,P)$ is any measure space, and the definitions, built on Mathlib's `IsPreBrownianReal` and its `HasLaw`, ask only that each finite vector of values be almost everywhere measurable (`AEMeasurable`), with the prescribed law. On a complete space that is measurability, so there the definitions are Øksendal's. On a space that is not complete they admit more: on Wiener space with its Borel $\sigma$-algebra, not completed, with canonical process $W$, a Borel null set $N$ and a subset $A\subseteq N$ that is not Borel, the family $B_t=W_t+\mathbf 1_A$ satisfies both definitions, with every path continuous, and $B_0=\mathbf 1_A$ is not measurable. The laws, the moments and independence do not see the difference; a statement that needs measurable values, such as the converse in [[Brownian-Motion-Coordinates]], asks for them.
- Time is $\mathbb R_{\ge0}$ (`NNReal`), as in Mathlib's `IsBrownianReal`.
- The definitions ask no filtration; Brownian motion with respect to a filtration is a separate notion, needed later for the Itô integral.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Stochastic.IsPreBrownianMotion`, in `AnalysisBase.Spec.Stochastic.BrownianMotion`

```lean
AnalysisBase.Stochastic.IsPreBrownianMotion.{u_1} {Ω : Type u_1} [MeasurableSpace Ω] {n : ℕ}
  (B : NNReal → Ω → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
  (P : MeasureTheory.Measure Ω) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
