---
type: "definition"
title: "Cube-to-torus function transfer"
summary: "Transfers any coordinate-space function on $\\mathbb{R}^d$ to the unit torus $\\mathbb{T}^d$ by evaluating along the measurable cell section."
tags: ["analysis", "domains", "torus"]
aliases: []
lean: ["AnalysisBase.Domains.cubeToTorus"]
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

For a natural number $d$, a target type $E$, and any function $f : \mathbb{R}^d \to E$ on coordinate space, the cube-to-torus transfer $\operatorname{cubeToTorus}(f) : \mathbb{T}^d \to E$ is defined at each $x \in \mathbb{T}^d$ by evaluating $f$ at the coordinate tuple of the measurable cell section $s(x) \in (0, 1]^d$ from [[Smooth-Periodic-Function]].

## Why it matters

Papers often formulate periodic functions on the half-open unit cube $[0, 1)^d$ in supremum-norm coordinates $\mathbb{R}^d$, whereas the library works on $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ with normalized Haar measure. This transfer bridges the two models without requiring periodicity of $f$ for measure-theoretic or $L^p$ properties.

## Proof idea

This is a direct definition composing $f$ with the coordinate projection of `torusSection d`.

## Fidelity

This is a project bridge definition connecting coordinate-space cube formulations with the library's torus model (`AnalysisBase.Spec.Domains.Torus`), motivated by periodic Sobolev theory (cf. Brezis (2011), Chapter 9, and `Torus-Measure`). No textbook theorem defines this exact Lean bridge.

Vacuity check: `cubeToTorus` is total for every dimension $d$ (including $d = 0$) and every target type $E$; it does not claim pointwise descent through the quotient for nonperiodic $f$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Domains.cubeToTorus`, in `AnalysisBase.Spec.Domains.CubeTorus`

```lean
AnalysisBase.Domains.cubeToTorus.{u_1} {d : ℕ} {E : Type u_1} (f : (Fin d → ℝ) → E)
  (x : UnitAddTorus (Fin d)) : E
```

## Lean dependencies

None with notes.
<!-- generated:end -->
