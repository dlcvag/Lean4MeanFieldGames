---
type: "theorem"
title: "The dual formula for distance"
summary: "The distance to a closed convex set is a maximum over the dual unit ball."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.distance_dual_max"]
challenge: "Challenges.AnalysisBase.Convex.Calculus"
task: "CONVEX-DISTANCE-DUALITY"
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["claude"]
---

## Statement

Let $E$ be a real Banach space, $C \subseteq E$ nonempty, closed and convex, and $x \in E$. Then there is $p \in E^*$ with $\Vert p\Vert \le 1$ and $\operatorname{dist}(x,C)=p(x)-\sup_C p$, and every $q \in E^*$ with $\Vert q\Vert \le 1$ satisfies $q(x)-\sup_C q \le \operatorname{dist}(x,C)$. Thus $\operatorname{dist}(x,C)=\max_{\Vert p\Vert \le 1}[p(x)-\sup_C p]$, with dual attainment and no nearest-point assumption. Closedness of $C$ and completeness of $E$ are hypotheses of this note.

Here $E$ and $F$ are real normed spaces, Banach where stated, functions take values in $[-\infty, +\infty]$, and continuous linear functionals are elements of the dual. A function is [[Proper-Function|proper]] if it never takes the value $-\infty$ and is finite somewhere, $\operatorname{dom} f = \{x : f(x) < +\infty\}$, convexity means convexity of $f$ on $\operatorname{dom} f$, $f^*$ is the [[Fenchel-Conjugate|conjugate]], $\partial f$ the [[Subdifferential|subdifferential]], $f \mathbin{\square} g$ the [[Infimal-Convolution|infimal convolution]], and $\Gamma_0$ the proper convex lower semicontinuous functions. $Jx$ is the canonical image of $x$ in the bidual. For a continuous linear $A : E \to F$, $P = \inf_x [f(x) + g(Ax)]$, $D(q) = -f^*(-A^*q) - g^*(q)$, and the qualification condition asks for $x_0 \in \operatorname{dom} f$ with $g$ finite and continuous at $Ax_0$.

## Why it matters

It's part of the convex duality chain that the owner has made the first priority, which the Gomes–Ricciardi paper (Section 4) and the stationary paper's weak-growth case use.

## Fidelity

The sources' distance formula for convex sets in a normed space needs neither closedness of $C$ nor completeness of $E$ (the distance to $C$ equals that to its closure, and the formula follows from Hahn–Banach); this note proves less, since it assumes $C$ closed and $E$ complete. Brezis (2011), Sections 1.2–1.5, and Ekeland and Témam (1999), Chapters I and III, treat these results; the ChatGPT-prepared lecture notes registered as `ConvexDualityLecture` prove each of them and served as the guide. Convexity is stated as convexity of the real values on the domain, because Mathlib has no scalar multiplication on the extended reals. The exact theorem numbers in the two books aren't checked here: an auditor should locate each result in them, in `literature/books/foundations/`, and report any that neither book states.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Calculus`

**Lean:** `AnalysisBase.Convex.distance_dual_max`, in `AnalysisBase.Convex.Calculus`

```lean
AnalysisBase.Convex.distance_dual_max.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] (C : Set E) (hC : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) (x : E) :
  ∃ p,
    ‖p‖ ≤ 1 ∧
      ↑(Metric.infDist x C) = ↑(p x) - ⨆ z ∈ C, ↑(p z) ∧
        ∀ (q : StrongDual ℝ E), ‖q‖ ≤ 1 → ↑(q x) - ⨆ z ∈ C, ↑(q z) ≤ ↑(Metric.infDist x C)
```

**Proof record:** [[Distance-Duality.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
