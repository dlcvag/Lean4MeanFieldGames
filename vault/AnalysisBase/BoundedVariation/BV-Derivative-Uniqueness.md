---
type: "theorem"
title: "Uniqueness of the BV derivative"
summary: "On an open set, two finite vector measures representing the same weak gradient and vanishing outside the set coincide."
tags: ["analysis", "bounded-variation", "project-lemma"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.gradient_unique"]
challenge: "Challenges.AnalysisBase.BoundedVariation.DerivativeInterface"
task: "BV-DERIVATIVE-UNIQUENESS"
sources: ["evansgariepy2015"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$, let $\Omega\subseteq\mathbb R^d$ be open, and let $u:\mathbb R^d\to\mathbb R$. If vector measures $D$ and $D'$ both represent the weak gradient of $u$ on $\Omega$, in the sense of [[BV-Derivative]], the derivative of a function of [[Bounded-Variation|bounded variation]], then $D=D'$.

## Why it matters

It is the uniqueness half of [[BV-Derivative-Uniqueness-And-Mass]], proved without the existence theorem.

## Proof idea

Each coordinate of $D-D'$ annihilates every $C^1$ function with compact support in $\Omega$. Smooth cutoffs and regularity of the finite variation measures separate the coordinates on Borel subsets of $\Omega$, and both measures vanish outside $\Omega$.

## Fidelity

A project lemma derived from Evans–Gariepy, revised edition, Theorem 5.1 (Structure Theorem) and its proof, pp. 194–195, and the derivative notation on p. 196. Theorem 5.1 asserts the existence of a Radon measure and a unit density representing the weak gradient of a function in $BV_{\mathrm{loc}}$, and does not assert uniqueness of a representing vector measure; uniqueness is derived here, not a separately numbered theorem, as in [[BV-Derivative-Uniqueness-And-Mass]]. Openness of $\Omega$ is needed: tests supported in $\Omega$ must see all of it.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.DerivativeInterface`

**Lean:** `AnalysisBase.BoundedVariation.gradient_unique`, in `AnalysisBase.BoundedVariation.DerivativeInterface`

```lean
AnalysisBase.BoundedVariation.gradient_unique {d : ℕ} {Ω : Set (AnalysisBase.BoundedVariation.E d)}
  (hΩ : IsOpen Ω) {u : AnalysisBase.BoundedVariation.E d → ℝ}
  {D D' :
    MeasureTheory.VectorMeasure (AnalysisBase.BoundedVariation.E d)
      (AnalysisBase.BoundedVariation.E d)}
  (hD : AnalysisBase.BoundedVariation.HasBVGradient Ω u D)
  (hD' : AnalysisBase.BoundedVariation.HasBVGradient Ω u D') : D = D'
```

**Proof record:** [[BV-Derivative-Uniqueness.proof]]

## Lean dependencies

- [[BV-Derivative]]
- [[Bounded-Variation]]
<!-- generated:end -->
