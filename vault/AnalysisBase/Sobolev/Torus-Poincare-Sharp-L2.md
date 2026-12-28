---
type: "theorem"
title: "L2 Poincaré–Wirtinger bound on the unit torus"
summary: "The L2 norm after subtracting the mean is at most 1/(2π) times the square root of the weak-gradient energy."
tags: ["analysis", "sobolev-spaces", "fourier-series"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_poincare_sharp_l2"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusFourier"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d$ be a nonnegative integer and let $\mathbb T^d=(\mathbb R/\mathbb Z)^d$ carry the
[[Torus-Measure|normalized Haar measure]] $\mu_d$. Let
$u\in W^{1,2}(\mathbb T^d)$ be real-valued, with value $u_0$ and coordinate
weak derivatives $g_j$ given by the projections in [[Torus-Sobolev-Space]].
Set $\overline u=\int_{\mathbb T^d}u_0\,d\mu_d$. Then
$$
\|u_0-\overline u\|_{L^2(\mu_d)}
\le\frac{1}{2\pi}
  \left(\sum_{j=1}^d\|g_j\|_{L^2(\mu_d)}^2\right)^{1/2},
$$
where $\overline u$ is identified with its constant $L^2$ class.

## Why it matters

The estimate controls a periodic Sobolev function modulo constants by its weak
gradient, with a dimension-independent numerical constant for the unit torus.

## Proof idea

Subtracting the mean removes the zero Fourier coefficient and leaves the other
coefficients unchanged. Every nonzero integer frequency satisfies $|k|^2\ge1$.
Parseval for the centered value and [[Torus-Gradient-Parseval]] therefore give
the squared inequality. Taking nonnegative square roots yields the stated
factor.

## Fidelity

For the Euclidean mean-subtraction inequality with an unspecified constant,
compare Evans, *Partial Differential Equations*, second edition, §5.8.1,
Theorem 1, printed p. 290, and Brezis, *Functional Analysis, Sobolev Spaces and
Partial Differential Equations* (2011), Chapter 9, Comment 3(A), printed
pp. 312–313. They treat bounded connected Euclidean domains with $C^1$
boundary; Evans assumes $1\le p<\infty$, while Brezis includes $p=\infty$.
These are contextual sources, not statements of this periodic Fourier bound.
Here the domain is the unit torus, the functions are real,
$p=2$, and the constant is explicitly $(2\pi)^{-1}$. No direct bibliography
source for this precise periodic bound was identified; it follows from the
Fourier identities in this module.

Despite the declaration's name, its conclusion proves the inequality only;
it does not assert optimality of the constant or classify equality cases.
Dimension zero is included, when the centered value and the empty gradient
energy both vanish. The right side uses the square-sum of coordinate derivative
norms, not the maximum norm of the bundled Sobolev space. The mean is a genuine
integral because $u_0\in L^2$ on a probability space, and subtracting `Lp.const`
is subtraction of an almost-everywhere class. The proof uses convergent Fourier
series, and $2\pi>0$ and the nonnegative gradient energy justify division and
the square root.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusFourier`

**Lean:** `AnalysisBase.Sobolev.torus_poincare_sharp_l2`, in `AnalysisBase.Sobolev.TorusFourier`

```lean
AnalysisBase.Sobolev.torus_poincare_sharp_l2 {d : ℕ} (u : ↥(AnalysisBase.Sobolev.Torus.W1p d 2)) :
  ‖AnalysisBase.Sobolev.Torus.value u -
        (MeasureTheory.Lp.const 2 (AnalysisBase.Domains.torusMeasure d))
          (∫ (x : UnitAddTorus (Fin d)),
            ↑↑(AnalysisBase.Sobolev.Torus.value u) x ∂AnalysisBase.Domains.torusMeasure d)‖ ≤
    (2 * Real.pi)⁻¹ * √(∑ i, ‖(AnalysisBase.Sobolev.Torus.gradient i) u‖ ^ 2)
```

**Proof record:** [[Torus-Poincare-Sharp-L2.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
