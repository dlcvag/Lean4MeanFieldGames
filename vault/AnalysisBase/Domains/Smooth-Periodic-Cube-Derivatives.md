---
type: "theorem"
title: "Coordinate derivatives of smooth periodic tests agree across norms"
summary: "The Euclidean partial derivative of a library `SmoothPeriodic d` test agrees at every point with its supremum-norm coordinate Fréchet derivative along the standard basis."
tags: ["analysis", "domains", "torus", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.SmoothPeriodic.cube_partialDeriv"]
challenge: "Challenges.AnalysisBase.Domains.CubeTorus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, let $\varphi$ be a [[Smooth-Periodic-Function|smooth periodic test function]] on Euclidean $\mathbb{R}^d$, let $i \in \{1, \dots, d\}$, and let $x \in \mathbb{R}^d$. Then the Euclidean $i$-th partial derivative $\partial_i \varphi(x)$ (from [[Smooth-Periodic-Function]]) equals the coordinate-space Fréchet derivative of $y \mapsto \varphi(y)$ at $x$ evaluated on the $i$-th standard basis vector $e_i$.

## Why it matters

Ensures that the partial derivative appearing in torus weak-derivative pairings matches the coordinate-space Fréchet derivative in cube weak-derivative pairings.

## Proof idea

Applies the chain rule (`fderiv_pi_transfer`) across the continuous linear equivalence between `Fin d → ℝ` and `EuclideanSpace ℝ (Fin d)`, using smoothness of `φ` (`φ.cube_smooth`).

## Fidelity

Project lemma: no source prints this statement. It is a bridge between the library's Euclidean and supremum-norm coordinate conventions, and it is proved here by the chain rule. Brezis (`brezisFunctionalAnalysisSobolev2010`) is cited as background on Sobolev spaces and periodic test functions only, not as the source of this identity. The theorem is in `AnalysisBase.Domains.CubeTorus`, included in `Challenges.AnalysisBase.Domains.CubeTorus`.

Vacuity check: `φ` is globally $C^\infty$ in both norms, so both `partialDeriv` and `fderiv` are genuine derivatives at every point $x$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.CubeTorus`

**Lean:** `AnalysisBase.Domains.SmoothPeriodic.cube_partialDeriv`, in `AnalysisBase.Domains.CubeTorus`

```lean
AnalysisBase.Domains.SmoothPeriodic.cube_partialDeriv {d : ℕ}
  (φ : AnalysisBase.Domains.SmoothPeriodic d) (i : Fin d) (x : Fin d → ℝ) :
  AnalysisBase.Domains.partialDeriv i φ.toFun (WithLp.toLp 2 x) =
    (fderiv ℝ (fun y => φ.toFun (WithLp.toLp 2 y)) x) ((Pi.basisFun ℝ (Fin d)) i)
```

**Proof record:** [[Smooth-Periodic-Cube-Derivatives.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
<!-- generated:end -->
