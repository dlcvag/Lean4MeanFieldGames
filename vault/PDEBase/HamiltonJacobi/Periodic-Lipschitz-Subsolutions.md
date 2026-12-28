---
type: "definition"
title: "Lipschitz periodic subsolutions of the cell problem at level c"
summary: "The functions v on R^n that are Lipschitz, Z^n-periodic and viscosity subsolutions of H(x, Dv) = c on R^n: the book's subsolutions v in Lip(T^n) of the cell problem at P = 0."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "weak-kam", "aubry-set"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.periodicLipschitzSubsolutions"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ and let $c \in \mathbb{R}$. The set of **Lipschitz periodic subsolutions** of $H(x, Dv) = c$ is the set of functions $v : \mathbb{R}^n \to \mathbb{R}$ such that

1. $v$ is Lipschitz,
2. $v$ is [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]]: $v(x + k) = v(x)$ for every $k \in \mathbb{Z}^n$ and every $x$, and
3. $v$ is a [[Static-Viscosity-Subsolution]] of $H(x, Dv) - c = 0$ on $\mathbb{R}^n$.

## Why it matters

It is the class over which the [[Periodic-Metric-Subsolution]] $S(x, y)$ takes its supremum, and the class of the strict subsolutions of [[Projected-Aubry-Set-Strict-Subsolution-Characterization]] and [[Strict-Subsolution-Off-Aubry-Set]]. It is the periodic counterpart of the global Lipschitz subsolutions of Chapter 2 ([[Admissible-Subsolution-Levels]]).

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), the class in the definition of $S(x, y)$, `chapter-weakkam.tex`, lines 1474–1477: $v \in \mathrm{Lip}(\mathbb{T}^n)$ a subsolution of `eq: cell 0 maximal sub`, $H(x, Du) = \overline{H}(0)$ in $\mathbb{T}^n$ (lines 1471–1473).
2. Differences from the book:
   - The level is a parameter $c$; the statements take $c = \overline{H}(0)$.
   - Functions on $\mathbb{T}^n$ are $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$, and subsets of $\mathbb{T}^n$ are given by their $\mathbb{Z}^n$-invariant lifts in $\mathbb{R}^n$. The subsolution property on $\mathbb{T}^n$ is read as the subsolution property on $\mathbb{R}^n$ of the periodic function, as [[Cell-Solution]] reads it.
3. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this class.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.periodicLipschitzSubsolutions`, in `PDEBase.Spec.HamiltonJacobi.AubrySet`

```lean
PDEBase.HamiltonJacobi.periodicLipschitzSubsolutions {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) :
  Set (EuclideanSpace ℝ (Fin n) → ℝ)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
