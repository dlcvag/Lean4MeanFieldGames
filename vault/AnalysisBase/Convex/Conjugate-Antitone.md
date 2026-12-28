---
type: "theorem"
title: "The conjugate reverses order"
summary: "A larger function has a smaller conjugate."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.conjugate_antitone"]
challenge: "Challenges.AnalysisBase.Convex.Conjugate"
task: "CONVEX-CONJUGATE-ANTITONE"
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["claude"]
---

## Statement

If proper $f \le  g$, then $g^* \le f^*$.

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

**Lean:** `AnalysisBase.Convex.conjugate_antitone`, in `AnalysisBase.Convex.Conjugate`

```lean
AnalysisBase.Convex.conjugate_antitone.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (f g : E → EReal) (hf : AnalysisBase.Convex.IsProper f) (hg : AnalysisBase.Convex.IsProper g)
  (hfg : ∀ (x : E), f x ≤ g x) (p : StrongDual ℝ E) :
  AnalysisBase.Convex.conjugate g p ≤ AnalysisBase.Convex.conjugate f p
```

**Proof record:** [[Conjugate-Antitone.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
- [[Proper-Function]]
<!-- generated:end -->
