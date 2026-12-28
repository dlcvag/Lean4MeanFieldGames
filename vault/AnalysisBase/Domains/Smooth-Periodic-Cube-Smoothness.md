---
type: "theorem"
title: "Library smooth periodic tests are smooth in coordinate space"
summary: "Reading a library `SmoothPeriodic d` test in supremum-norm coordinates yields a $C^\\infty$ function on $\\mathbb{R}^d$."
tags: ["analysis", "domains", "torus", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.SmoothPeriodic.cube_smooth"]
challenge: "Challenges.AnalysisBase.Domains.CubeTorus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ and let $\varphi$ be a [[Smooth-Periodic-Function|smooth periodic test function]] on Euclidean $\mathbb{R}^d$. Then the coordinate-space function $x \mapsto \varphi(x)$ on supremum-norm $\mathbb{R}^d$ is $C^\infty$.

## Why it matters

Allows library `SmoothPeriodic d` test functions to be substituted directly into cube-side weak-derivative equations.

## Proof idea

Compose $\varphi$'s smoothness with the continuous linear equivalence `PiLp.continuousLinearEquiv 2 ℝ` from `Fin d → ℝ` to `EuclideanSpace ℝ (Fin d)`.

## Fidelity

Project bridge theorem in `AnalysisBase.Domains.CubeTorus`, included in `Challenges.AnalysisBase.Domains.CubeTorus`. It is a project lemma with no printed source: Brezis is cited as background only, for weak derivatives against smooth tests (chapter 9), and prints no theorem about the library's `SmoothPeriodic` bundle or about changing from Euclidean to supremum-norm coordinates. The proof composes the bundle's smoothness field with a continuous linear equivalence; periodicity is not used.

Vacuity check: `SmoothPeriodic d` is inhabited (e.g., constant functions), and `ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω)` is Mathlib's genuine $C^\infty$ predicate.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.CubeTorus`

**Lean:** `AnalysisBase.Domains.SmoothPeriodic.cube_smooth`, in `AnalysisBase.Domains.CubeTorus`

```lean
AnalysisBase.Domains.SmoothPeriodic.cube_smooth {d : ℕ}
  (φ : AnalysisBase.Domains.SmoothPeriodic d) : ContDiff ℝ ↑⊤ fun x => φ.toFun (WithLp.toLp 2 x)
```

**Proof record:** [[Smooth-Periodic-Cube-Smoothness.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
<!-- generated:end -->
