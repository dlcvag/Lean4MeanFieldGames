---
type: "theorem"
title: "The subdifferential at a point of differentiability"
summary: "At an interior point where a convex function is differentiable, its subdifferential is the derivative alone."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.subdifferential_eq_singleton_of_hasFDerivAt"]
challenge: "Challenges.AnalysisBase.Convex.Subgradients"
task: "CONVEX-SUBDIFFERENTIAL-DIFFERENTIABLE"
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["claude"]
---

## Statement

At an interior-domain point where the real representative of proper convex $f$ has Fréchet derivative $p$, $\partial f(x) = {p}$.

Here $E$ and $F$ are real normed spaces, Banach where stated, functions take values in $[-\infty, +\infty]$, and continuous linear functionals are elements of the dual. A function is [[Proper-Function|proper]] if it never takes the value $-\infty$ and is finite somewhere, $\operatorname{dom} f = \{x : f(x) < +\infty\}$, convexity means convexity of $f$ on $\operatorname{dom} f$, $f^*$ is the [[Fenchel-Conjugate|conjugate]], $\partial f$ the [[Subdifferential|subdifferential]], $f \mathbin{\square} g$ the [[Infimal-Convolution|infimal convolution]], and $\Gamma_0$ the proper convex lower semicontinuous functions. $Jx$ is the canonical image of $x$ in the bidual. For a continuous linear $A : E \to F$, $P = \inf_x [f(x) + g(Ax)]$, $D(q) = -f^*(-A^*q) - g^*(q)$, and the qualification condition asks for $x_0 \in \operatorname{dom} f$ with $g$ finite and continuous at $Ax_0$.

## Why it matters

It's part of the convex duality chain that the owner has made the first priority, which the Gomes–Ricciardi paper (Section 4) and the stationary paper's weak-growth case use.

## Fidelity

Brezis (2011), Sections 1.2–1.5, and Ekeland and Témam (1999), Chapters I and III, treat these results; the ChatGPT-prepared lecture notes registered as `ConvexDualityLecture` prove each of them and served as the guide. Convexity is stated as convexity of the real values on the domain, because Mathlib has no scalar multiplication on the extended reals. The exact theorem numbers in the two books aren't checked here: an auditor should locate each result in them, in `literature/books/foundations/`, and report any that neither book states.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Subgradients`

**Lean:** `AnalysisBase.Convex.subdifferential_eq_singleton_of_hasFDerivAt`, in `AnalysisBase.Convex.Subgradients`

```lean
AnalysisBase.Convex.subdifferential_eq_singleton_of_hasFDerivAt.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : AnalysisBase.Convex.IsProper f)
  (hc : ConvexOn ℝ {x | f x < ⊤} fun x => (f x).toReal) (x : E) (hx : x ∈ interior {y | f y < ⊤})
  (p : StrongDual ℝ E) (hd : HasFDerivAt (fun y => (f y).toReal) p x) :
  AnalysisBase.Convex.subdifferential f x = {p}
```

**Proof record:** [[Subdifferential-Differentiable.proof]]

## Lean dependencies

- [[Proper-Function]]
- [[Subdifferential]]
<!-- generated:end -->
