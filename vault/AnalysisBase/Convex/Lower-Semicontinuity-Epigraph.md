---
type: "theorem"
title: "Lower semicontinuity through the epigraph"
summary: "A proper function is lower semicontinuous exactly when its epigraph is closed."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.lowerSemicontinuous_iff_closed_real_epigraph"]
challenge: "Challenges.AnalysisBase.Convex.Interfaces"
task: "CONVEX-LOWERSEMICONTINUOUS-IFF-CLOSED-REAL-EPIGRAPH"
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["claude"]
---

## Statement

Let $E$ be a real normed space and $f : E \to [-\infty,+\infty]$ proper. Then $f$ is lower semicontinuous for the norm topology if and only if the real-height epigraph $\{(x,t) \in E\times\mathbb R : f(x) \le t\}$ is closed in $E \times \mathbb R$. The properness hypothesis is a restriction of the general equivalence.

Here $E$ and $F$ are real normed spaces, functions take values in $[-\infty, +\infty]$, and continuous linear functionals are elements of the dual. A function is **proper** if it never takes the value $-\infty$ and is finite somewhere ([[Proper-Function]]), $\operatorname{dom} f = \{x : f(x) < +\infty\}$, $f^*$ is the [[Fenchel-Conjugate|conjugate]], $\partial f$ the [[Subdifferential|subdifferential]], and $\Gamma_0$ the proper functions that are convex on their domain and lower semicontinuous. $Jx$ is the canonical image of $x$ in the bidual. For a continuous linear $A : E \to F$, $P = \inf_x [f(x) + g(Ax)]$, $D(q) = -f^*(-A^*q) - g^*(q)$, and the qualification condition asks for $x_0 \in \operatorname{dom} f$ with $g$ finite and continuous at $Ax_0$.

## Why it matters

It connects this project's conventions, or Mathlib's separation theorems, to the convex duality chain.

## Fidelity

The sources (Brezis (2011), Chapter 1, and Ekeland and Témam (1999), Chapter I) state the equivalence between lower semicontinuity and a closed epigraph for arbitrary extended-real functions, including improper ones; this note proves less, since it assumes $f$ is proper (never $-\infty$ and finite somewhere), which excludes the cases of a function that takes the value $-\infty$ or is identically $+\infty$. These are interface results: the first two translate between this project's extended-real conventions and real-valued epigraphs, and the last three are separation corollaries of Mathlib's geometric Hahn–Banach theorem, as in Brezis (2011), Section 1.2. The ChatGPT-prepared lecture notes registered as `ConvexDualityLecture` use each of them.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Interfaces`

**Lean:** `AnalysisBase.Convex.lowerSemicontinuous_iff_closed_real_epigraph`, in `AnalysisBase.Convex.Interfaces`

```lean
AnalysisBase.Convex.lowerSemicontinuous_iff_closed_real_epigraph.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : AnalysisBase.Convex.IsProper f) :
  LowerSemicontinuous f ↔ IsClosed {z | f z.1 ≤ ↑z.2}
```

**Proof record:** [[Lower-Semicontinuity-Epigraph.proof]]

## Lean dependencies

- [[Proper-Function]]
<!-- generated:end -->
