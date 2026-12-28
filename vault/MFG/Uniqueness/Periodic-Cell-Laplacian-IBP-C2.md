---
type: "theorem"
title: "Periodic cell integration by parts for the Laplacian"
summary: "Integrating the Laplacian of a C2 periodic function against a C1 periodic function over the unit cell transfers one derivative with no boundary term."
tags: ["mfg", "uniqueness", "calculus", "periodic"]
aliases: []
lean: ["MFG.Uniqueness.periodic_cell_laplacian_ibp_c2"]
challenge: "Challenges.MFG.Uniqueness.LasryLionsMonotone"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number and let $u, v : \mathbb{R}^d \to \mathbb{R}$ be [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] functions with $u \in C^2(\mathbb{R}^d)$ and $v \in C^1(\mathbb{R}^d)$. Then, integrating over the [[Torus-Measure|unit cell]] $(0, 1]^d$,
$$
\int_{(0,1]^d} \Delta u(x)\, v(x)\, dx
= -\int_{(0,1]^d} \sum_{i=1}^d \partial_i u(x)\, \partial_i v(x)\, dx,
$$
where $\Delta u$ is the [[Euclidean-Spatial-Laplacian|spatial Laplacian]] of $u$ and $\partial_i$ denotes the $i$-th [[Smooth-Periodic-Function|coordinate partial derivative]].

## Why it matters

It is the second-order integration-by-parts identity used to pass from classical to weak Fokker–Planck formulations in both stationary and time-dependent periodic mean-field game systems.

## Proof idea

Expand the spatial Laplacian as $\sum_i \partial_i(\partial_i u)$, interchange the finite sum with the integral over $(0,1]^d$ using continuity of $\partial_i(\partial_i u) v$ and $\partial_i u \, \partial_i v$, and apply the periodic $C^1$ cell integration-by-parts lemma (`periodic_cell_integration_by_parts_c1`) to each pair $(\partial_i u, v)$.

## Fidelity

Source: standard periodic Green's first identity on $\mathbb{T}^d$ used in Gomes, Pimentel, and Voskanyan (2016), Chapter 1, §1.1.5, Theorem 1.3, printed p. 13.

Vacuity check: `ContDiff ℝ 2 u` ensures that `u`, `partialDeriv i u`, and `spatialLaplacian u` are continuous and all Fréchet derivatives are genuine; `ContDiff ℝ 1 v` ensures `v` and `partialDeriv i v` are continuous and genuine. Because `euclideanCell d ⊆ [0, 1]^d` has compact closure, both integrands are genuinely integrable on `euclideanCell d`. Stated in the challenge `Challenges.MFG.Uniqueness.LasryLionsMonotone`; the derivative `spatialLaplacian` it uses is in `lean/MFG/Spec/Uniqueness/Basic.lean`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.LasryLionsMonotone`

**Lean:** `MFG.Uniqueness.periodic_cell_laplacian_ibp_c2`, in `MFG.Uniqueness.LasryLionsMonotone`

```lean
MFG.Uniqueness.periodic_cell_laplacian_ibp_c2 {d : ℕ} (u v : EuclideanSpace ℝ (Fin d) → ℝ)
  (hu_per : AnalysisBase.Domains.IsPeriodic u) (hv_per : AnalysisBase.Domains.IsPeriodic v)
  (hu_reg : ContDiff ℝ 2 u) (hv_reg : ContDiff ℝ 1 v) :
  ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
      MFG.Uniqueness.spatialLaplacian u x * v x =
    -∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
        ∑ i, AnalysisBase.Domains.partialDeriv i u x * AnalysisBase.Domains.partialDeriv i v x
```

**Proof record:** [[Periodic-Cell-Laplacian-IBP-C2.proof]]

## Lean dependencies

- [[Euclidean-Spatial-Laplacian]]
- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
