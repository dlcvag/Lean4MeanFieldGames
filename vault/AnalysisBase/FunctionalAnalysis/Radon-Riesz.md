---
type: "theorem"
title: "The Radon\u2013Riesz property"
summary: "In a uniformly convex space, weak convergence with no loss of norm gives strong convergence."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.tendsto_of_weakly_tendsto_of_norm_le"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.RadonRiesz"
task: "RADON-RIESZ"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $E$ be a uniformly convex real normed space. If $u_n \rightharpoonup x$ weakly in $E$ and $\limsup_n \Vert u_n\Vert \le \Vert x\Vert$, then $u_n \to x$ in norm.

Here $E$ is a real normed space, $u_n \rightharpoonup x$ means $f(u_n) \to f(x)$ for every continuous linear functional $f$ on $E$, and $f_n \overset{*}{\rightharpoonup} f$ means $f_n(x) \to f(x)$ for every $x \in E$.

## Why it matters

Strong convergence of densities and gradients is what lets the existence proofs pass to the limit in nonlinear terms. These results upgrade the weak or pointwise convergence that compactness gives to strong convergence, or identify the weak limit with the pointwise one.

## Fidelity

Brezis (2011), Proposition 3.32, printed p. 78, for a uniformly convex Banach space. Completeness isn't used: the proof needs only uniform convexity and weak lower semicontinuity of the norm, which holds in every normed space, by Hahn–Banach. Section 14 of `plan.md` allows the normed setting. Uniform convexity is Mathlib's `UniformConvexSpace`, which asks that unit vectors at distance at least $\varepsilon$ have $\Vert x + y\Vert \le 2 - \delta$; that's equivalent to Brezis's definition, printed p. 76, by scaling. The hypothesis $\limsup_n \Vert u_n\Vert \le \Vert x\Vert$ is written as its definition, that $\Vert u_n\Vert \le \Vert x\Vert + \varepsilon$ eventually for every $\varepsilon > 0$, which avoids Lean's junk value of `limsup` for sequences that aren't bounded. Weak convergence is written through its definition, Brezis, Proposition 3.5(i).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.RadonRiesz`

**Lean:** `AnalysisBase.FunctionalAnalysis.tendsto_of_weakly_tendsto_of_norm_le`, in `AnalysisBase.FunctionalAnalysis.RadonRiesz`

```lean
AnalysisBase.FunctionalAnalysis.tendsto_of_weakly_tendsto_of_norm_le.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E] {u : ℕ → E} {x : E}
  (hweak : ∀ (f : StrongDual ℝ E), Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f x)))
  (hnorm : ∀ (ε : ℝ), 0 < ε → ∀ᶠ (n : ℕ) in Filter.atTop, ‖u n‖ ≤ ‖x‖ + ε) :
  Filter.Tendsto u Filter.atTop (nhds x)
```

**Proof record:** [[Radon-Riesz.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
