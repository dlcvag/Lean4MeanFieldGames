---
type: "theorem"
title: "Zero duality gap and subgradients"
summary: "A feasible primal-dual pair has zero gap exactly when the subgradient conditions hold."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.zero_gap_iff_subgradients"]
challenge: "Challenges.AnalysisBase.Convex.Optimality"
task: "CONVEX-ZERO-GAP-SUBGRADIENTS"
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["claude"]
---

## Statement

For a primal/dual feasible pair, its zero Fenchel gap is equivalent to $-A^*q \in  \partial f(x)$ and $q \in  \partial g(Ax)$.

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

**Lean:** `AnalysisBase.Convex.zero_gap_iff_subgradients`, in `AnalysisBase.Convex.Optimality`

```lean
AnalysisBase.Convex.zero_gap_iff_subgradients.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → EReal)
  (g : F → EReal) (hf : AnalysisBase.Convex.IsProper f) (hg : AnalysisBase.Convex.IsProper g)
  (A : E →L[ℝ] F) (x : E) (q : StrongDual ℝ F) (hfx : f x < ⊤) (hgx : g (A x) < ⊤)
  (hfp : AnalysisBase.Convex.conjugate f (-q ∘SL A) < ⊤)
  (hgp : AnalysisBase.Convex.conjugate g q < ⊤) :
  f x + g (A x) + AnalysisBase.Convex.conjugate f (-q ∘SL A) + AnalysisBase.Convex.conjugate g q =
      0 ↔
    -q ∘SL A ∈ AnalysisBase.Convex.subdifferential f x ∧
      q ∈ AnalysisBase.Convex.subdifferential g (A x)
```

**Proof record:** [[Zero-Gap-Subgradients.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
- [[Proper-Function]]
- [[Subdifferential]]
<!-- generated:end -->
