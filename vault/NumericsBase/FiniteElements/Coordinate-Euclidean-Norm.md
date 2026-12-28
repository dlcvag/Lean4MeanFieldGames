---
type: "definition"
title: "Coordinate Euclidean Norm"
summary: "The Euclidean norm on coordinate space R^d, defined as the square root of the dot product of a vector with itself."
tags: ["analysis", "finite-elements", "meshes", "definition"]
aliases: ["Euclidean Norm on Fin d -> R"]
lean: ["NumericsBase.FiniteElements.euclideanNorm"]
sources: []
authored_by: ["antigravity"]
---

## Statement

For $d \in \mathbb{N}$ and a vector $p \in \mathbb{R}^d$ (represented as a function on $\{0, \dots, d - 1\}$), the coordinate Euclidean norm of $p$ is

$$\lvert p \rvert = \sqrt{p \cdot p} = \sqrt{\sum_{k=0}^{d-1} p_k^2}.$$

## Why it matters

In Mathlib, the default norm on `Fin d → ℝ` is the supremum norm. Defining the Euclidean norm explicitly allows mesh diameters, inscribed balls, and shape-regularity to use Euclidean geometry while keeping coordinate space `Fin d → ℝ`.

## Proof idea

Direct definition via `Real.sqrt (dotProduct p p)`.

## Fidelity

Matches the Euclidean norm used in Ern and Guermond (2021), Chapters 7, 8, and 11 (key `ernFiniteElementsApproximation2021` in `bibliography/proposed.bib`), and the standalone MFG finite-element challenge. Vacuity check: `dotProduct p p` is always nonnegative, so `Real.sqrt` is well-defined and agrees with the standard Euclidean norm.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `NumericsBase.FiniteElements.euclideanNorm`, in `NumericsBase.Spec.FiniteElements.Mesh`

```lean
NumericsBase.FiniteElements.euclideanNorm {d : ℕ} (p : Fin d → ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
