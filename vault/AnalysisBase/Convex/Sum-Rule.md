---
type: "theorem"
title: "The subdifferential sum rule"
summary: "Under the qualification condition, the subdifferential of a sum with a linear composition is the sum of subdifferentials."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.sum_comp_subdifferential"]
challenge: "Challenges.AnalysisBase.Convex.Optimality"
task: "CONVEX-SUM-RULE"
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["claude"]
---

## Statement

Let $E$ and $F$ be real Banach spaces, $f : E \to [-\infty,+\infty]$ and $g : F \to [-\infty,+\infty]$ proper, convex on their domains and lower semicontinuous, and $A : E \to F$ continuous linear. Assume the qualification condition below. Then for every $x \in E$ with $f(x)<+\infty$ and $g(Ax)<+\infty$, $$\partial (f+g\circ A)(x) = \{u+A^*q : u\in \partial f(x),\ q\in \partial g(Ax)\}.$$ Completeness of $E$ and $F$ and lower semicontinuity of $f$ and $g$ are hypotheses of this note.

Here $E$ and $F$ are real normed spaces, Banach where stated, functions take values in $[-\infty, +\infty]$, and continuous linear functionals are elements of the dual. A function is [[Proper-Function|proper]] if it never takes the value $-\infty$ and is finite somewhere, $\operatorname{dom} f = \{x : f(x) < +\infty\}$, convexity means convexity of $f$ on $\operatorname{dom} f$, $f^*$ is the [[Fenchel-Conjugate|conjugate]], $\partial f$ the [[Subdifferential|subdifferential]], $f \mathbin{\square} g$ the [[Infimal-Convolution|infimal convolution]], and $\Gamma_0$ the proper convex lower semicontinuous functions. $Jx$ is the canonical image of $x$ in the bidual. For a continuous linear $A : E \to F$, $P = \inf_x [f(x) + g(Ax)]$, $D(q) = -f^*(-A^*q) - g^*(q)$, and the qualification condition asks for $x_0 \in \operatorname{dom} f$ with $g$ finite and continuous at $Ax_0$.

## Why it matters

It's part of the convex duality chain that the owner has made the first priority, which the Gomes–Ricciardi paper (Section 4) and the stationary paper's weak-growth case use.

## Fidelity

The sources' sum rule under the continuity qualification condition holds for proper convex functions on normed spaces, without completeness and without lower semicontinuity; this note proves less, since it additionally assumes $E$ and $F$ complete and $f$, $g$ lower semicontinuous (the regularity hypotheses of the Fenchel–Rockafellar form in the lecture notes). Brezis (2011), Sections 1.2–1.5, and Ekeland and Témam (1999), Chapters I and III, treat these results; the ChatGPT-prepared lecture notes registered as `ConvexDualityLecture` prove each of them and served as the guide. Convexity is stated as convexity of the real values on the domain, because Mathlib has no scalar multiplication on the extended reals. The exact theorem numbers in the two books aren't checked here: an auditor should locate each result in them, in `literature/books/foundations/`, and report any that neither book states.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Optimality`

**Lean:** `AnalysisBase.Convex.sum_comp_subdifferential`, in `AnalysisBase.Convex.Optimality`

```lean
AnalysisBase.Convex.sum_comp_subdifferential.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] (f : E → EReal) (g : F → EReal)
  (hf : AnalysisBase.Convex.IsProper f) (hg : AnalysisBase.Convex.IsProper g)
  (hfc : ConvexOn ℝ {x | f x < ⊤} fun x => (f x).toReal)
  (hgc : ConvexOn ℝ {y | g y < ⊤} fun y => (g y).toReal) (hfl : LowerSemicontinuous f)
  (hgl : LowerSemicontinuous g) (A : E →L[ℝ] F)
  (hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x)) (x : E) (hfx : f x < ⊤)
  (hgx : g (A x) < ⊤) :
  AnalysisBase.Convex.subdifferential (fun z => f z + g (A z)) x =
    {p |
      ∃ u ∈ AnalysisBase.Convex.subdifferential f x,
        ∃ q ∈ AnalysisBase.Convex.subdifferential g (A x), p = u + q ∘SL A}
```

**Proof record:** [[Sum-Rule.proof]]

## Lean dependencies

- [[Proper-Function]]
- [[Subdifferential]]
<!-- generated:end -->
