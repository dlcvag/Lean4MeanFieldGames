---
type: "theorem"
title: "Representation by affine minorants"
summary: "A lower semicontinuous proper convex function is the supremum of its continuous affine minorants."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.affine_minorant_representation"]
challenge: "Challenges.AnalysisBase.Convex.Biconjugation"
task: "CONVEX-AFFINE-MINORANT-REPRESENTATION"
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["claude"]
---

## Statement

Such $f(x)$ is the extended supremum of the values of all its continuous affine minorants. Includes points outside $\operatorname{dom} f$ and vertical-separator cases.

Here $E$ and $F$ are real normed spaces, Banach where stated, functions take values in $[-\infty, +\infty]$, and continuous linear functionals are elements of the dual. A function is [[Proper-Function|proper]] if it never takes the value $-\infty$ and is finite somewhere, $\operatorname{dom} f = \{x : f(x) < +\infty\}$, convexity means convexity of $f$ on $\operatorname{dom} f$, $f^*$ is the [[Fenchel-Conjugate|conjugate]], $\partial f$ the [[Subdifferential|subdifferential]], $f \mathbin{\square} g$ the [[Infimal-Convolution|infimal convolution]], and $\Gamma_0$ the proper convex lower semicontinuous functions. $Jx$ is the canonical image of $x$ in the bidual. For a continuous linear $A : E \to F$, $P = \inf_x [f(x) + g(Ax)]$, $D(q) = -f^*(-A^*q) - g^*(q)$, and the qualification condition asks for $x_0 \in \operatorname{dom} f$ with $g$ finite and continuous at $Ax_0$.

## Why it matters

It's part of the convex duality chain that the owner has made the first priority, which the Gomes–Ricciardi paper (Section 4) and the stationary paper's weak-growth case use.

## Fidelity

Brezis (2011), Sections 1.2–1.5, and Ekeland and Témam (1999), Chapters I and III, treat these results; the ChatGPT-prepared lecture notes registered as `ConvexDualityLecture` prove each of them and served as the guide. Convexity is stated as convexity of the real values on the domain, because Mathlib has no scalar multiplication on the extended reals. The exact theorem numbers in the two books aren't checked here: an auditor should locate each result in them, in `literature/books/foundations/`, and report any that neither book states.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Biconjugation`

**Lean:** `AnalysisBase.Convex.affine_minorant_representation`, in `AnalysisBase.Convex.Biconjugation`

```lean
AnalysisBase.Convex.affine_minorant_representation.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (f : E → EReal) (hf : AnalysisBase.Convex.IsProper f)
  (hc : ConvexOn ℝ {x | f x < ⊤} fun x => (f x).toReal) (hl : LowerSemicontinuous f) (x : E) :
  f x = ⨆ p, ⨆ c, ⨆ (_ : ∀ (y : E), ↑(p y - c) ≤ f y), ↑(p x - c)
```

**Proof record:** [[Affine-Minorant-Representation.proof]]

## Lean dependencies

- [[Proper-Function]]
<!-- generated:end -->
