---
type: "theorem"
title: "Subgradients from a local upper bound"
summary: "A proper convex function bounded above near a point has a subgradient there."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.subdifferential_nonempty_of_upper_bound"]
challenge: "Challenges.AnalysisBase.Convex.Subgradients"
task: "CONVEX-SUBGRADIENT-UPPER-BOUND"
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["claude"]
---

## Statement

Proper convex $f$ bounded above on a neighborhood of $x$ has a continuous subgradient at $x$; neither completeness nor lower semicontinuous is required.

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

**Lean:** `AnalysisBase.Convex.subdifferential_nonempty_of_upper_bound`, in `AnalysisBase.Convex.Subgradients`

```lean
AnalysisBase.Convex.subdifferential_nonempty_of_upper_bound.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : AnalysisBase.Convex.IsProper f)
  (hc : ConvexOn ℝ {x | f x < ⊤} fun x => (f x).toReal) (x : E) (r M : ℝ) (hr : 0 < r)
  (hb : ∀ y ∈ Metric.ball x r, f y ≤ ↑M) : (AnalysisBase.Convex.subdifferential f x).Nonempty
```

**Proof record:** [[Subgradient-Upper-Bound.proof]]

## Lean dependencies

- [[Proper-Function]]
- [[Subdifferential]]
<!-- generated:end -->
