---
type: "theorem"
title: "BV functions are those with a finite derivative measure"
summary: "On an open set, a function is in BV exactly when its distributional gradient is a finite vector measure vanishing outside the set."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.memBV_iff_gradient"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DerivativeInterface"
task: "BV-FINITE-DERIVATIVE-REPRESENTATION"
sources: ["evansgariepy2015"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$, let $\Omega\subseteq\mathbb R^d$ be open, and let $u:\mathbb R^d\to\mathbb R$. Then $u\in BV(\Omega)$, in the sense of [[Bounded-Variation]], if and only if there is a finite $\mathbb R^d$-valued vector measure $D$ on $\mathbb R^d$ that represents the weak gradient of $u$ on $\Omega$, in the sense of [[BV-Derivative]]; in particular $\lvert D\rvert(\mathbb R^d\setminus\Omega)=0$.

## Why it matters

It connects the test-field definition of BV with the derivative-measure definition, so either can be used. With [[BV-Derivative-Uniqueness-And-Mass]] it makes the derivative measure a well-defined object of a BV function.

## Proof idea

The reverse direction is [[BV-Membership-Of-Finite-Derivative]]. For the forward direction, the divergence pairing is a linear functional on compactly supported $C^1$ fields in $\Omega$ bounded by $V_\Omega(u)$ in the uniform norm. Extend it with the same bound (Hahn–Banach), pass through the closed unit ball of $\mathbb R^d$ to obtain a positive functional, represent its compactly supported part by Riesz–Markov–Kakutani, map the resulting measure weighted by the unit vector to the position variable, and restrict to $\Omega$. This gives $D$ with $\lvert D\rvert(\mathbb R^d)\le V_\Omega(u)$.

## Fidelity

Evans–Gariepy, revised edition, Definition 5.1(i), p. 194; Theorem 5.1, pp. 194–195; §5.1 Remarks (ii)–(iii), p. 197. The source's locally finite derivative on $\Omega$ is specialized to an integrable function with finite variation, and the measure lives on all of $\mathbb R^d$ with no mass outside $\Omega$, which excludes boundary atoms. The norm is Euclidean. Globally defined $C^1$ tests with compact support in $\Omega$ implement the source's tests by extension by zero.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DerivativeInterface`

**Lean:** `AnalysisBase.BoundedVariation.memBV_iff_gradient`, in `AnalysisBase.BoundedVariation.DerivativeInterface`

```lean
AnalysisBase.BoundedVariation.memBV_iff_gradient {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} (hΩ : IsOpen Ω)
  (u : AnalysisBase.BoundedVariation.E d → ℝ) :
  AnalysisBase.BoundedVariation.MemBV Ω u ↔ ∃ D, AnalysisBase.BoundedVariation.HasBVGradient Ω u D
```

**Proof record:** [[BV-Finite-Derivative-Representation.proof]]

## Lean dependencies

- [[BV-Derivative]]
- [[Bounded-Variation]]
<!-- generated:end -->
