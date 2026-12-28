---
type: "theorem"
title: "Quantitative strict separation"
summary: "A closed convex set missing a ball is separated from its centre with a margin."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.quantitative_strict_separation"]
challenge: "Challenges.AnalysisBase.Convex.Interfaces"
task: "CONVEX-QUANTITATIVE-STRICT-SEPARATION"
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["claude"]
---

## Statement

If nonempty closed convex $C$ misses $B(x,r)$, $r>0$, some nonzero continuous $p$ satisfies $\sup_C p + r\Vert p\Vert  \le  p(x)$.

Here $E$ and $F$ are real normed spaces, functions take values in $[-\infty, +\infty]$, and continuous linear functionals are elements of the dual. A function is **proper** if it never takes the value $-\infty$ and is finite somewhere ([[Proper-Function]]), $\operatorname{dom} f = \{x : f(x) < +\infty\}$, $f^*$ is the [[Fenchel-Conjugate|conjugate]], $\partial f$ the [[Subdifferential|subdifferential]], and $\Gamma_0$ the proper functions that are convex on their domain and lower semicontinuous. $Jx$ is the canonical image of $x$ in the bidual. For a continuous linear $A : E \to F$, $P = \inf_x [f(x) + g(Ax)]$, $D(q) = -f^*(-A^*q) - g^*(q)$, and the qualification condition asks for $x_0 \in \operatorname{dom} f$ with $g$ finite and continuous at $Ax_0$.

## Why it matters

It connects this project's conventions, or Mathlib's separation theorems, to the convex duality chain.

## Fidelity

These are interface results: the first two translate between this project's extended-real conventions and real-valued epigraphs, and the last three are separation corollaries of Mathlib's geometric Hahn–Banach theorem, as in Brezis (2011), Section 1.2. The ChatGPT-prepared lecture notes registered as `ConvexDualityLecture` use each of them.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Interfaces`

**Lean:** `AnalysisBase.Convex.quantitative_strict_separation`, in `AnalysisBase.Convex.Interfaces`

```lean
AnalysisBase.Convex.quantitative_strict_separation.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (C : Set E) (hC : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) (x : E)
  (r : ℝ) (hr : 0 < r) (hdis : Disjoint (Metric.ball x r) C) :
  ∃ p, p ≠ 0 ∧ (⨆ y ∈ C, ↑(p y)) + ↑(r * ‖p‖) ≤ ↑(p x)
```

**Proof record:** [[Quantitative-Separation.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
