---
type: "theorem"
title: "Density of periodic C1 tests in the cylinder Sobolev space"
summary: "Periodic C1 tests approximate a cylinder Sobolev element in value and every first derivative for finite p."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.cylinder_sobolev_test_density"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderDensity"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$, $T\in\mathbb R$, and $1\le p<\infty$. Equip
$\mathbb R\times\mathbb T^d$ with [[Cylinder-Measure]],
$$
\mu_{d,T}=(\mathcal L^1\!\restriction(0,T))\otimes m_{\mathbb T^d},
$$
where the spatial Haar measure has mass $1$. Let $u$ belong to the
[[Cylinder-Sobolev-Space|cylinder Sobolev graph]], and denote its value, time-derivative,
and spatial-derivative coordinates by $v$, $g_t$, and $g_i$ in $L^p(\mu_{d,T})$.
These are the coordinate projections of the graph, with weak derivatives as in
[[Cylinder-Weak-Derivatives]].

There exists a sequence $(\varphi_k)_{k\in\mathbb N}$ of
[[Cylinder-Test-Function|periodic $C^1$ cylinder tests]] such that, writing $\varphi_k$,
$\partial_t\varphi_k$, and $\partial_i\varphi_k$ for their descended values and classical
derivatives,
$$
\begin{aligned}
\|\varphi_k-v\|_{L^p(\mu_{d,T})}&\longrightarrow 0,\\
\|\partial_t\varphi_k-g_t\|_{L^p(\mu_{d,T})}&\longrightarrow 0,\\
\|\partial_i\varphi_k-g_i\|_{L^p(\mu_{d,T})}&\longrightarrow 0
\quad\text{for every }i\in\{0,\ldots,d-1\}.
\end{aligned}
$$
Each test extends to a globally $C^1$ real-valued function on
$\mathbb R\times\mathbb R^d$, integer-periodic in space. No time-face vanishing or
compact-support condition is imposed. The norms may be computed using representatives of
the coordinate classes. The statement includes $T\le0$, when the measure is zero, and
$d=0$, when there are no spatial coordinates.

## Why it matters

Simultaneous approximation of a value and its first derivatives lets classical identities
pass to the cylinder Sobolev graph. Allowing nonzero time faces is needed when the Sobolev
element has no boundary condition.

## Proof idea

For $T>0$, convolve in time and on the torus, then evaluate at the inward affine time change
$t\mapsto r+(1-2r/T)t$. The time kernel stays inside the interval. Weak spatial derivatives
commute with smoothing; the time derivative gains the factor $1-2r/T$. Approximate-identity
convergence in $L^p$, with $r\to0$, gives all three limits for the same sequence. For
$T\le0$, the constant-one sequence suffices because every displayed seminorm is zero.

## Fidelity

Evans, *Partial Differential Equations*, second edition (2010), Chapter 5, §5.3.3,
Theorem 3, printed p. 266 (PDF p. 281), proves approximation in $W^{k,p}(U)$ for
$1\le p<\infty$ on a bounded Euclidean domain with $C^1$ boundary, by functions smooth
up to the boundary. The formal statement is the first-order periodic-cylinder counterpart.
It uses unnormalized Lebesgue time measure and normalized spatial Haar measure, and
asserts globally extended $C^1$ periodic approximants. It does not assert $C^\infty$
regularity or higher-order approximation.

Lean expresses the limits componentwise using the extended $L^p$ seminorm `eLpNorm`
and representatives of the graph's three coordinate projections. This is the displayed
finite-exponent convergence; no graph embedding of tests appears in the signature.
The exponent is an extended nonnegative real with `Fact (1 ≤ p)` and `p ≠ ⊤`.
The graph uses the project's periodic $C^1$ weak-test convention, including zero time
faces for time tests. The approximating tests themselves have unrestricted time faces.

All natural dimensions and all real horizons are allowed, including the zero-measure
case $T\le0$. For positive time, the graph coordinates belong to $L^p$ and the tests and
their classical derivatives are bounded on the finite cylinder. Thus the seminorms are
genuine finite quantities, and bundled $C^1$ regularity prevents junk derivative values.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderDensity`

**Lean:** `AnalysisBase.Sobolev.cylinder_sobolev_test_density`, in `AnalysisBase.Sobolev.CylinderDensity`

```lean
AnalysisBase.Sobolev.cylinder_sobolev_test_density {d : ℕ} {T : ℝ} {p : ENNReal} [Fact (1 ≤ p)]
  (hp : p ≠ ⊤) (u : AnalysisBase.Sobolev.Cylinder.SobolevGraph d T p) :
  ∃ φ,
    Filter.Tendsto
        (fun k =>
          MeasureTheory.eLpNorm
            ((φ k).toCylinder - ↑↑((AnalysisBase.Sobolev.Cylinder.valueMap d T p) u)) p
            (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
          (fun k =>
            MeasureTheory.eLpNorm
              ((φ k).timeDeriv - ↑↑((AnalysisBase.Sobolev.Cylinder.timeDerivativeMap d T p) u)) p
              (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
          Filter.atTop (nhds 0) ∧
        ∀ (i : Fin d),
          Filter.Tendsto
            (fun k =>
              MeasureTheory.eLpNorm
                ((φ k).spaceDeriv i -
                  ↑↑((AnalysisBase.Sobolev.Cylinder.spaceDerivativeMap d T p i) u))
                p (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
            Filter.atTop (nhds 0)
```

**Proof record:** [[Cylinder-Sobolev-Test-Density.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Sobolev-Space]]
- [[Cylinder-Test-Function]]
<!-- generated:end -->
