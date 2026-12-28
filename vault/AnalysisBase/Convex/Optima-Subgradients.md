---
type: "theorem"
title: "Optima satisfy the subgradient conditions"
summary: "When the values agree, optimal pairs satisfy the subgradient conditions."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.optima_satisfy_subgradients_of_strong_duality"]
challenge: "Challenges.AnalysisBase.Convex.Optimality"
task: "CONVEX-OPTIMA-SUBGRADIENTS"
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["claude"]
---

## Statement

Whenever primal/dual values agree, every finite primal minimizer paired with any dual maximizer satisfies the subgradient conditions. FR supplies this value equality under the qualification condition.

Here $E$ and $F$ are real normed spaces, Banach where stated, functions take values in $[-\infty, +\infty]$, and continuous linear functionals are elements of the dual. A function is [[Proper-Function|proper]] if it never takes the value $-\infty$ and is finite somewhere, $\operatorname{dom} f = \{x : f(x) < +\infty\}$, convexity means convexity of $f$ on $\operatorname{dom} f$, $f^*$ is the [[Fenchel-Conjugate|conjugate]], $\partial f$ the [[Subdifferential|subdifferential]], $f \mathbin{\square} g$ the [[Infimal-Convolution|infimal convolution]], and $\Gamma_0$ the proper convex lower semicontinuous functions. $Jx$ is the canonical image of $x$ in the bidual. For a continuous linear $A : E \to F$, $P = \inf_x [f(x) + g(Ax)]$, $D(q) = -f^*(-A^*q) - g^*(q)$, and the qualification condition asks for $x_0 \in \operatorname{dom} f$ with $g$ finite and continuous at $Ax_0$.

## Why it matters

It's part of the convex duality chain that the owner has made the first priority, which the Gomes–Ricciardi paper (Section 4) and the stationary paper's weak-growth case use.

## Fidelity

Brezis (2011), Sections 1.2–1.5, and Ekeland and Témam (1999), Chapters I and III, treat these results; the ChatGPT-prepared lecture notes registered as `ConvexDualityLecture` prove each of them and served as the guide. Convexity is stated as convexity of the real values on the domain, because Mathlib has no scalar multiplication on the extended reals. The exact theorem numbers in the two books aren't checked here: an auditor should locate each result in them, in `literature/books/foundations/`, and report any that neither book states.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Optimality`

**Lean:** `AnalysisBase.Convex.optima_satisfy_subgradients_of_strong_duality`, in `AnalysisBase.Convex.Optimality`

```lean
AnalysisBase.Convex.optima_satisfy_subgradients_of_strong_duality.{u_1, u_2} {E : Type u_1}
  {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (f : E → EReal) (g : F → EReal) (hf : AnalysisBase.Convex.IsProper f)
  (hg : AnalysisBase.Convex.IsProper g) (A : E →L[ℝ] F) (x : E) (q : StrongDual ℝ F) (hfx : f x < ⊤)
  (hgx : g (A x) < ⊤) (hmin : ∀ (z : E), f x + g (A x) ≤ f z + g (A z))
  (hmax :
    ∀ (q' : StrongDual ℝ F),
      -AnalysisBase.Convex.conjugate f (-q' ∘SL A) - AnalysisBase.Convex.conjugate g q' ≤
        -AnalysisBase.Convex.conjugate f (-q ∘SL A) - AnalysisBase.Convex.conjugate g q)
  (hstrong :
    ⨅ z, f z + g (A z) =
      ⨆ q', -AnalysisBase.Convex.conjugate f (-q' ∘SL A) - AnalysisBase.Convex.conjugate g q') :
  -q ∘SL A ∈ AnalysisBase.Convex.subdifferential f x ∧
    q ∈ AnalysisBase.Convex.subdifferential g (A x)
```

**Proof record:** [[Optima-Subgradients.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
- [[Proper-Function]]
- [[Subdifferential]]
<!-- generated:end -->
