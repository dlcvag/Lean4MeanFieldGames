---
type: "theorem"
title: "Subgradients of an infimal convolution"
summary: "At an attained decomposition, the subdifferential of an infimal convolution is the intersection of subdifferentials."
tags: ["analysis", "convexity", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.infConvolution_subgradient_at_minimizer"]
challenge: "Challenges.AnalysisBase.Convex.Calculus"
task: "CONVEX-INFIMAL-CONVOLUTION-SUBGRADIENT"
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["claude"]
---

## Statement

For proper $f,g$, if a finite decomposition at $y$ attains $(f \mathbin{\square} g)(x)$, then $p\in \partial (f \mathbin{\square} g)(x)$ iff $p\in \partial f(y)$ and $p\in \partial g(x-y)$. No convexity is needed.

Here $E$ and $F$ are real normed spaces, Banach where stated, functions take values in $[-\infty, +\infty]$, and continuous linear functionals are elements of the dual. A function is [[Proper-Function|proper]] if it never takes the value $-\infty$ and is finite somewhere, $\operatorname{dom} f = \{x : f(x) < +\infty\}$, convexity means convexity of $f$ on $\operatorname{dom} f$, $f^*$ is the [[Fenchel-Conjugate|conjugate]], $\partial f$ the [[Subdifferential|subdifferential]], $f \mathbin{\square} g$ the [[Infimal-Convolution|infimal convolution]], and $\Gamma_0$ the proper convex lower semicontinuous functions. $Jx$ is the canonical image of $x$ in the bidual. For a continuous linear $A : E \to F$, $P = \inf_x [f(x) + g(Ax)]$, $D(q) = -f^*(-A^*q) - g^*(q)$, and the qualification condition asks for $x_0 \in \operatorname{dom} f$ with $g$ finite and continuous at $Ax_0$.

## Why it matters

It's part of the convex duality chain that the owner has made the first priority, which the Gomes–Ricciardi paper (Section 4) and the stationary paper's weak-growth case use.

## Fidelity

No located source states this result. Brezis (2011), Exercise 1.23, pp. 26–27, defines the infimal convolution and treats its conjugate, but not its subgradients. Ekeland and Témam (1999), Chapter I, Definition 5.1, gives the subgradient convention used here. The ChatGPT-prepared lecture notes, `ConvexDualityLecture`, don't treat infimal convolution. The statement is a project lemma that follows directly from these two definitions: hold one component of the decomposition fixed to get each support inequality, and add the two inequalities and take the infimum for the converse. The hypothesis that the decomposition at $y$ attains the infimum is the lemma's own premise, and no book has been checked for it. Convexity is stated as convexity of the real values on the domain, because Mathlib has no scalar multiplication on the extended reals.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Calculus`

**Lean:** `AnalysisBase.Convex.infConvolution_subgradient_at_minimizer`, in `AnalysisBase.Convex.Calculus`

```lean
AnalysisBase.Convex.infConvolution_subgradient_at_minimizer.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : E → EReal) (hf : AnalysisBase.Convex.IsProper f)
  (hg : AnalysisBase.Convex.IsProper g) (x y : E) (p : StrongDual ℝ E) (hfy : f y < ⊤)
  (hgxy : g (x - y) < ⊤) (hmin : AnalysisBase.Convex.infConvolution f g x = f y + g (x - y)) :
  p ∈ AnalysisBase.Convex.subdifferential (AnalysisBase.Convex.infConvolution f g) x ↔
    p ∈ AnalysisBase.Convex.subdifferential f y ∧ p ∈ AnalysisBase.Convex.subdifferential g (x - y)
```

**Proof record:** [[Infimal-Convolution-Subgradient.proof]]

## Lean dependencies

- [[Infimal-Convolution]]
- [[Proper-Function]]
- [[Subdifferential]]
<!-- generated:end -->
