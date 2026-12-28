---
type: "definition"
title: "Bochner integral"
summary: "Bochner integral of a Banach-space-valued function with respect to a measure."
tags: ["analysis", "measure-theory", "lp"]
aliases: []
lean: ["MeasureTheory.integral"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \Sigma, \mu)$ be a measure space and let $G$ be a normed $\mathbb{R}$-vector space. The Bochner integral $\int_\alpha f(x)\, d\mu(x)$ (*MeasureTheory.integral* $\mu\; f$) of a function $f : \alpha \to G$ is defined as follows: when $G$ is a complete normed space (Banach space) and $f$ is [[Mathlib-Integrable|Bochner integrable]] with respect to $\mu$, $\int_\alpha f(x)\, d\mu(x) \in G$ is the continuous linear extension to $L^1(\alpha, \mu; G)$ of the integral of integrable simple functions $\sum_{k} \mu(A_k)_{\mathbb{R}} \cdot v_k$; otherwise, $\int_\alpha f(x)\, d\mu(x) = 0$. Integration over a subset $s \subseteq \alpha$, written $\int_{x \in s} f(x)\, d\mu(x)$, is defined as the Bochner integral with respect to the restricted measure $\mu|_s$.

## Why it matters

Used in [[Lp-Duality-Finite-Measure]], [[Lp-Duality-Sigma-Finite]], [[Linfty-Weak-Star-Compactness]], [[Dunford-Pettis]], [[L1-Weak-AE-Strong]], and [[Weak-Limit-Of-L1-Limit]] to express duality pairings and $L^1$ norm convergence.

## Behaviour

- Returns $0 \in G$ when $f$ is not `Integrable f μ` (for example, when $f$ is not almost-everywhere strongly measurable or when $\int_\alpha^- \|f(x)\|_e\, d\mu(x) = \infty$).
- Returns $0 \in G$ when the codomain $G$ does not satisfy `CompleteSpace G`.

## Fidelity

Matches the standard Bochner integral on Banach spaces (and the Lebesgue integral when $G = \mathbb{R}$), made total on all functions $f : \alpha \to G$ by returning $0$ outside the domain of `Integrable f μ` or when $G$ is incomplete.

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `MeasureTheory.integral`, in `Mathlib.MeasureTheory.Integral.Bochner.Basic`

```lean
MeasureTheory.integral.{u_6, u_7} {α : Type u_6} {G : Type u_7} [NormedAddCommGroup G]
  [NormedSpace ℝ G] {x✝ : MeasurableSpace α} (μ : MeasureTheory.Measure α) (f : α → G) : G
```

## Lean dependencies

None with notes.
<!-- generated:end -->
