---
type: "theorem"
title: "Fourier coefficients of weak derivatives on the torus"
summary: "Taking a coordinate weak derivative multiplies each Fourier coefficient by its frequency times 2πi."
tags: ["analysis", "sobolev-spaces", "fourier-series"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_mFourierCoeff_gradient"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusFourier"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d$ be a nonnegative integer and let $\mathbb T^d=(\mathbb R/\mathbb Z)^d$ carry the
[[Torus-Measure|normalized Haar measure]] $\mu_d$. For $1\le p\le\infty$, let
$u\in W^{1,p}(\mathbb T^d)$ be real-valued, with value $u_0$ and coordinate weak
derivatives $g_j$ given by the projections in [[Torus-Sobolev-Space]]. For an
integrable real-valued function $f$, write
$$
\widehat f(k)=\int_{\mathbb T^d} f(x)e^{-2\pi\mathrm{i}k\cdot x}\,d\mu_d(x),
\qquad k\in\mathbb Z^d,
$$
where $\mathrm{i}^2=-1$. Then, for every $j\in\{1,\ldots,d\}$ and every
$k\in\mathbb Z^d$,
$$
\widehat{g_j}(k)=2\pi\mathrm{i}k_j\widehat{u_0}(k).
$$

## Why it matters

This connects the weak-gradient definition to Fourier analysis. It supplies the
multiplier used in [[Torus-H1-Fourier-Characterization]] and
[[Torus-Gradient-Parseval]].

## Proof idea

Test the weak derivative identity against the cosine and sine of
$-2\pi k\cdot x$. Their classical derivatives identify the real and imaginary
parts of the desired coefficient, which combine into the complex equality.

## Fidelity

Evans, *Partial Differential Equations*, second edition, §5.8.5, proof of
Theorem 8, formula (21), printed p. 298 (the theorem is on p. 297), gives the
Fourier-transform derivative identity for complex functions on $\mathbb R^n$.
Here the setting is the
unit torus with Fourier series and real Sobolev functions. The convention
$e^{-2\pi\mathrm{i}k\cdot x}$ produces the factor $2\pi\mathrm{i}k_j$.
The result treats one first-order derivative and extends the source's $L^2$
setting to every $1\le p\le\infty$ using bounded smooth periodic tests.

Lean uses `Torus.value` and `Torus.gradient` for the almost-everywhere classes
and `UnitAddTorus.mFourierCoeff` after coercion from real to complex values.
Both classes are integrable because the measure has mass one and $p\ge1$;
the Fourier integrals therefore do not use the nonintegrable default value.
Changing representatives does not change the coefficients. Dimension zero is
allowed, but there is then no coordinate $j$ to quantify over.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusFourier`

**Lean:** `AnalysisBase.Sobolev.torus_mFourierCoeff_gradient`, in `AnalysisBase.Sobolev.TorusFourier`

```lean
AnalysisBase.Sobolev.torus_mFourierCoeff_gradient {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (u : ↥(AnalysisBase.Sobolev.Torus.W1p d p)) (i : Fin d) (k : Fin d → ℤ) :
  UnitAddTorus.mFourierCoeff (fun x => ↑(↑↑((AnalysisBase.Sobolev.Torus.gradient i) u) x)) k =
    2 * ↑Real.pi * Complex.I * ↑(k i) *
      UnitAddTorus.mFourierCoeff (fun x => ↑(↑↑(AnalysisBase.Sobolev.Torus.value u) x)) k
```

**Proof record:** [[Torus-Fourier-Coefficient-Weak-Derivative.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
