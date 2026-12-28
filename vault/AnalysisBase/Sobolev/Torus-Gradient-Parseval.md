---
type: "theorem"
title: "Parseval identity for the weak gradient on the torus"
summary: "The sum of the squared L2 norms of the weak derivatives equals 4π² times the squared-frequency-weighted Fourier energy."
tags: ["analysis", "sobolev-spaces", "fourier-series"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_gradient_parseval"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusFourier"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d$ be a nonnegative integer and let $\mathbb T^d=(\mathbb R/\mathbb Z)^d$ carry the
[[Torus-Measure|normalized Haar measure]] $\mu_d$. Let
$u\in W^{1,2}(\mathbb T^d)$ be real-valued, and write $u_0$ and $g_j$ for its
value and coordinate weak-derivative projections in [[Torus-Sobolev-Space]].
With
$$
\widehat{u_0}(k)=\int_{\mathbb T^d}u_0(x)e^{-2\pi\mathrm{i}k\cdot x}\,d\mu_d(x),
$$
one has
$$
\sum_{j=1}^d\|g_j\|_{L^2(\mu_d)}^2
=4\pi^2\sum_{k\in\mathbb Z^d}
  \left(\sum_{j=1}^d k_j^2\right)|\widehat{u_0}(k)|^2.
$$

## Why it matters

This identifies the weak-gradient energy with a Fourier sum and yields the
explicit bound in [[Torus-Poincare-Sharp-L2]].

## Proof idea

Apply the complex Fourier Parseval identity to each real coordinate weak
derivative, embedded into complex $L^2$. Substitute the coefficient formula
from [[Torus-Fourier-Coefficient-Weak-Derivative]] and sum over the finitely
many coordinates. The factor $4\pi^2$ is the squared modulus of $2\pi\mathrm{i}$.

## Fidelity

Evans, *Partial Differential Equations*, second edition, §5.8.5, Theorem 8(ii),
printed p. 297, gives a two-sided comparison of the complex $H^k(\mathbb R^n)$ norm
with a weighted Fourier-transform norm. This result is a first-order periodic
energy identity obtained by Parseval, rather than a literal restatement of that
comparison. It uses real functions, lattice frequencies, and unit Haar mass;
the chosen Fourier modes fix the exact factor $4\pi^2$.

The left side is the sum of squared coordinate $L^2$ norms. It is not the
square of the maximum graph norm carried by `Torus.W1p`. The proof establishes
convergence of the series with `HasSum` before passing to Lean's `tsum`, so the
identity does not rely on the default value of a divergent sum. The coefficients
are integrals of integrable functions and are independent of representatives.
For $d=0$, both sides are zero.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusFourier`

**Lean:** `AnalysisBase.Sobolev.torus_gradient_parseval`, in `AnalysisBase.Sobolev.TorusFourier`

```lean
AnalysisBase.Sobolev.torus_gradient_parseval {d : ℕ} (u : ↥(AnalysisBase.Sobolev.Torus.W1p d 2)) :
  ∑ i, ‖(AnalysisBase.Sobolev.Torus.gradient i) u‖ ^ 2 =
    4 * Real.pi ^ 2 *
      ∑' (k : Fin d → ℤ),
        (∑ i, ↑(k i) ^ 2) *
          ‖UnitAddTorus.mFourierCoeff (fun x => ↑(↑↑(AnalysisBase.Sobolev.Torus.value u) x)) k‖ ^ 2
```

**Proof record:** [[Torus-Gradient-Parseval.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
