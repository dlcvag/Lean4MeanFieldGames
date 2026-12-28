---
type: "theorem"
title: "Zero subgradient and minimizers"
summary: "Zero is a subgradient at a point exactly when the point is a global minimizer."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.zero_mem_subdifferential_iff"]
challenge: "Challenges.AnalysisBase.Convex.Conjugate"
task: "CONVEX-ZERO-MEM-SUBDIFFERENTIAL-IFF"
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["claude"]
---

## Statement

At a finite point of proper $f$, $0 \in  \partial f(x)$ iff $x$ is a global minimizer.

Here $E$ and $F$ are real normed spaces, functions take values in $[-\infty, +\infty]$, and continuous linear functionals are elements of the dual. A function is **proper** if it never takes the value $-\infty$ and is finite somewhere ([[Proper-Function]]), $\operatorname{dom} f = \{x : f(x) < +\infty\}$, $f^*$ is the [[Fenchel-Conjugate|conjugate]], $\partial f$ the [[Subdifferential|subdifferential]], and $\Gamma_0$ the proper functions that are convex on their domain and lower semicontinuous. $Jx$ is the canonical image of $x$ in the bidual. For a continuous linear $A : E \to F$, $P = \inf_x [f(x) + g(Ax)]$, $D(q) = -f^*(-A^*q) - g^*(q)$, and the qualification condition asks for $x_0 \in \operatorname{dom} f$ with $g$ finite and continuous at $Ax_0$.

## Why it matters

It belongs to the basic calculus of conjugates that Fenchel–Rockafellar duality and the papers use.

## Fidelity

Brezis (2011), Section 1.4, defines the conjugate and proves Fenchel–Young for lower semicontinuous convex functions; Ekeland and Témam (1999), Chapter I, Sections 4–5, define conjugates and subdifferentials for functions with values in $[-\infty, +\infty]$, and these statements follow their conventions. The ChatGPT-prepared lecture notes registered as `ConvexDualityLecture` prove each of these too, and served as the guide. Convexity is stated as convexity of the real values on the domain, because Mathlib has no scalar multiplication on the extended reals.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Conjugate`

**Lean:** `AnalysisBase.Convex.zero_mem_subdifferential_iff`, in `AnalysisBase.Convex.Conjugate`

```lean
AnalysisBase.Convex.zero_mem_subdifferential_iff.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (f : E → EReal) (hf : AnalysisBase.Convex.IsProper f) (x : E) (hx : f x < ⊤) :
  0 ∈ AnalysisBase.Convex.subdifferential f x ↔ ∀ (y : E), f x ≤ f y
```

**Proof record:** [[Subdifferential-Zero-Minimizer.proof]]

## Lean dependencies

- [[Proper-Function]]
- [[Subdifferential]]
<!-- generated:end -->
