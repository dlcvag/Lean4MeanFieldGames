---
type: "theorem"
title: "Space-time Poincaré–Wirtinger inequality on the cylinder"
summary: "For 1 ≤ p ≤ ∞, the cylinder mean controls the constant part, and time and spatial derivative Lp norms bound the remaining oscillation with explicit dependence on the time horizon."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.cylinder_poincare_wirtinger"]
challenge: "Challenges.AnalysisBase.Sobolev.CylinderPoincare"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude", "codex"]
---

## Statement

Let $d\in\mathbb N$, $T>0$, and $1\le p\le\infty$. On
$\mathbb T^d=(\mathbb R/\mathbb Z)^d$, let $\mu_d$ be
[[Torus-Measure|Haar probability measure]], and use the
[[Cylinder-Measure|cylinder measure]]
$$
\mu_{d,T}=(\mathcal L^1\!\restriction(0,T))\otimes\mu_d.
$$
Let $u$ belong to the [[Cylinder-Sobolev-Space|first-order cylinder Sobolev graph]]
with exponent $p$. Write $f$, $g_t$, and $g_i$ for representatives of its value,
weak time derivative, and $i$th weak spatial derivative, respectively. Thus these
components belong to $L^p(\mu_{d,T})$. Define the cylinder mean by
$$
\bar f=\frac1T\int_{\mathbb R\times\mathbb T^d}f(w)\,d\mu_{d,T}(w).
$$
Then
$$
\|f-\bar f\|_{L^p(\mu_{d,T})}
\le(d+1)\left(T\|g_t\|_{L^p(\mu_{d,T})}
  +\sum_{i=1}^d\|g_i\|_{L^p(\mu_{d,T})}\right).
$$
No initial or terminal boundary value is prescribed. The statement includes $d=0$,
when the spatial sum is empty and the factor $d+1$ is $1$.

## Why it matters

This bounds a space-time Sobolev function modulo constants by its first weak derivatives.
The explicit time-horizon factor separates temporal variation from periodic spatial
oscillation, making the estimate useful for cylinder energy and coercivity arguments.

## Proof idea

Let $m(t)$ be the spatial mean and decompose
$f(t,x)-\bar f=(f(t,x)-m(t))+(m(t)-\bar f)$.
Apply [[Cylinder-Spatial-Poincare-Wirtinger]] to the first term. For the second, use the
canonical time representative: increments of its spatial mean are bounded by the
cylinder $L^1$ norm of the weak time derivative. Average in time and use Hölder's
inequality to obtain the bound $T\|g_t\|_{L^p}$. The triangle inequality yields separate
coefficients $1$ and $d$ for the temporal and spatial contributions. Enlarge both to
$d+1$ to obtain the stated estimate.

At $p=\infty$ the argument is the same: the time-mean estimate is already stated for all
$1\le p\le\infty$, and the spatial estimate at $p=\infty$ goes slice by slice through the
Lipschitz representative of a $W^{1,\infty}$ torus function, then essential suprema (see
[[Cylinder-Spatial-Poincare-Wirtinger]]).

## Fidelity

This adapts Evans (2010), §5.8.1, Theorem 1 (Poincaré's inequality), printed p. 290,
and Brezis (2011), Comments on Chapter 9, 3(A), printed pp. 312–313, following §9.8.
Evans assumes a bounded, connected open Euclidean domain with $C^1$ boundary; Brezis
gives the related connected-domain mean-subtraction estimate in his bounded-domain
discussion. Both use an unspecified constant and a full-gradient norm. Brezis states
$p=\infty$ for connected $C^1$ domains, without proof; the endpoint of this periodic
cylinder estimate holds here, with the same constants, and is ours. The torus step at
$p=\infty$ uses a Lipschitz representative, not density, which fails in $W^{1,\infty}$.
Neither source states the displayed periodic-cylinder formula or its explicit constants.

The formal domain is the unit spatial torus times the open time interval, with Haar
probability measure in space and unnormalized Lebesgue measure in time. Its mass is
$T$, explaining the factor $1/T$ in the mean. The estimate separates time and spatial
derivatives, using a sum of coordinate $L^p$ norms with a factor $T$ on the time term.
The common factor $d+1$ is nonoptimal. The module also proves a stronger estimate with
separate coefficients $1$ and $d$, but that is not this note's target and no optimality
claim is made.

Lean's `SobolevGraph` supplies the value and derivative classes through `valueMap`,
`timeDerivativeMap`, and `spaceDerivativeMap`; these are the components named in the
Statement, not the graph's maximum norm. Their weak relations use the periodic $C^1$
tests of [[Cylinder-Weak-Derivatives]], with zero time faces for time tests only. There
is no boundary condition on the value itself. The exponent is an extended nonnegative
real with `Fact (1 ≤ p)` and $p=\infty$ included, and norms are extended `eLpNorm` values.
The $L^p$ assumptions on a finite measure make the integrals and right-hand side finite;
$T>0$ makes division by $T$ nondegenerate. Almost-everywhere changes of representatives
do not change the conclusion. Dimension zero is included, reducing to a time-interval
estimate.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderPoincare`

**Lean:** `AnalysisBase.Sobolev.cylinder_poincare_wirtinger`, in `AnalysisBase.Sobolev.CylinderPoincare`

```lean
AnalysisBase.Sobolev.cylinder_poincare_wirtinger {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ENNReal}
  [Fact (1 ≤ p)] (u : AnalysisBase.Sobolev.Cylinder.SobolevGraph d T p) :
  MeasureTheory.eLpNorm
      (fun z =>
        ↑↑((AnalysisBase.Sobolev.Cylinder.valueMap d T p) u) z -
          T⁻¹ *
            ∫ (w : ℝ × UnitAddTorus (Fin d)),
              ↑↑((AnalysisBase.Sobolev.Cylinder.valueMap d T p) u)
                w ∂AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T)
      p (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T) ≤
    (↑d + 1) *
      (ENNReal.ofReal T *
          MeasureTheory.eLpNorm (↑↑((AnalysisBase.Sobolev.Cylinder.timeDerivativeMap d T p) u)) p
            (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T) +
        ∑ i,
          MeasureTheory.eLpNorm (↑↑((AnalysisBase.Sobolev.Cylinder.spaceDerivativeMap d T p i) u)) p
            (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T))
```

**Proof record:** [[Cylinder-Poincare-Wirtinger.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Sobolev-Space]]
<!-- generated:end -->
