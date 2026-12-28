---
type: "theorem"
title: "Conditional expectation is an orthogonal projection"
summary: "For a σ-algebra H ⊆ F and a real X ∈ L²(P), the orthogonal projection of X onto the subspace of L²(P) of H-measurable functions is E[X | H] (Øksendal, Lemma 6.1.1)."
tags: ["analysis", "stochastic", "conditional-expectation", "filtering", "oksendal"]
aliases: ["Oksendal Lemma 6.1.1", "conditional expectation as a projection"]
lean: ["AnalysisBase.Stochastic.starProjection_lpMeas_ae_eq_condExp"]
challenge: "Challenges.AnalysisBase.Stochastic.ConditionalExpectationProjection"
task: "OKSENDAL-CONDITIONAL-EXPECTATION-PROJECTION"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a probability space, $\mathcal H\subseteq\mathcal F$ a $\sigma$-algebra and $X\in L^2(P)$ real. Let
$$\mathcal N=\{Y\in L^2(P);\ Y\text{ is }\mathcal H\text{-measurable}\},$$
a closed subspace of the Hilbert space $L^2(P)$, and $P_{\mathcal N}$ the orthogonal projection of $L^2(P)$ onto $\mathcal N$. Then
$$P_{\mathcal N}(X)=E[X\mid\mathcal H]\qquad\text{almost surely.}$$

## Why it matters

It is the first step of the filtering problem of Chapter 6: the best $\mathcal G_t$-measurable estimate of the state is a projection ([[Filtering-Best-Estimate]]), so the Kalman–Bucy filter becomes a question of Hilbert space geometry. Lemma 6.2.2 ([[Gaussian-Linear-Estimate]]) compares this projection with the projection onto the linear span of the observations.

## Proof idea

The book's proof: $P_{\mathcal N}(X)$ is $\mathcal H$-measurable and $X-P_{\mathcal N}(X)$ is orthogonal to $\mathcal N$, in particular to $\mathbf 1_A$ for $A\in\mathcal H$, so $\int_AP_{\mathcal N}(X)\,dP=\int_AX\,dP$ for all $A\in\mathcal H$, and the conditional expectation is unique. In Lean the identity is almost by definition: Mathlib defines the conditional expectation of a square integrable function as this projection (`condExpL2`), and `MemLp.condExpL2_ae_eq_condExp` identifies it with `condExp`.

## Fidelity

Øksendal (6th edition), Lemma 6.1.1, printed p. 87: if $\mathcal H\subset\mathcal F$ is a $\sigma$-algebra, $X\in L^2(P)$ is $\mathcal F$-measurable, and $\mathcal N$ is the subspace of the $\mathcal H$-measurable elements of $L^2(P)$, with orthogonal projection $P_{\mathcal N}$, then $P_{\mathcal N}(X)=E[X|\mathcal H]$. Differences, to be confirmed by the owner:

- $\mathcal N$ is Mathlib's `lpMeas ℝ ℝ H 2 P`: the elements of $L^2(P)$ that have an $\mathcal H$-measurable representative. This is how "$Y$ is $\mathcal H$-measurable" reads for elements of $L^2(P)$, which are classes of functions.
- The projection is `Submodule.starProjection`, a map from $L^2(P)$ to itself with range $\mathcal N$. It exists because $\mathcal N$ is complete, which Mathlib derives from $\mathcal H\subseteq\mathcal F$. The statement passes that inclusion as a `Fact` built inside it (`haveI`).
- $X\in L^2(P)$ is `MemLp X 2 P`. That asks $X$ to be almost everywhere equal to an $\mathcal F$-measurable function, not $\mathcal F$-measurable itself; both give the same element of $L^2(P)$.
- The equality is almost sure, between the projection, a class of $L^2(P)$, and Mathlib's `P[X | H]`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ConditionalExpectationProjection`

**Lean:** `AnalysisBase.Stochastic.starProjection_lpMeas_ae_eq_condExp`, in `AnalysisBase.Stochastic.ConditionalExpectationProjection`

```lean
AnalysisBase.Stochastic.starProjection_lpMeas_ae_eq_condExp.{u_1} {Ω : Type u_1}
  {H mΩ : MeasurableSpace Ω} {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
  (hH : H ≤ mΩ) {X : Ω → ℝ} (hX : MeasureTheory.MemLp X 2 P) :
  ↑↑((MeasureTheory.lpMeas ℝ ℝ H 2 P).starProjection (MeasureTheory.MemLp.toLp X hX)) =ᵐ[P] P[X | H]
```

**Proof record:** [[Conditional-Expectation-Projection.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
