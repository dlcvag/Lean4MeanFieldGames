---
type: "theorem"
title: "Continuity from a local bound"
summary: "A linear functional dominated by a function bounded near zero is continuous."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.continuous_of_dominated_local_upper_bound"]
challenge: "Challenges.AnalysisBase.Convex.Interfaces"
task: "CONVEX-CONTINUOUS-OF-DOMINATED-LOCAL-UPPER-BOUND"
sources: ["brezisFunctionalAnalysisSobolev2010", "Ekeland"]
authored_by: ["claude"]
---

## Statement

Let $p : E \to \mathbb{R}$ be a real-valued function and $G : E \to \mathbb{R}$ a linear map with $G \le p$ everywhere. If $p \le K$ on a ball of positive radius about zero, for some $K \ge 0$, then $G$ is continuous. Sublinearity of $p$ isn't needed.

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

**Lean:** `AnalysisBase.Convex.continuous_of_dominated_local_upper_bound`, in `AnalysisBase.Convex.Interfaces`

```lean
AnalysisBase.Convex.continuous_of_dominated_local_upper_bound.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (p : E → ℝ) (G : E →ₗ[ℝ] ℝ) (hG : ∀ (x : E), G x ≤ p x)
  (r K : ℝ) (hr : 0 < r) (hK : 0 ≤ K) (hb : ∀ x ∈ Metric.ball 0 r, p x ≤ K) : Continuous ⇑G
```

**Proof record:** [[Continuity-Local-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
