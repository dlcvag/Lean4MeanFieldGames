---
type: "theorem"
title: "Discrete Poincaré inequality on the periodic grid"
summary: "On the periodic grid Z/N with mesh 1/N, N at least 2 and sum of y equal to zero, 4N^2 sin^2(pi/N) times the squared discrete L2 norm of y is at most the squared discrete L2 norm of D_+y."
tags: ["numerics", "finite-differences", "fourier-series", "project-lemma"]
aliases: []
lean: ["NumericsBase.Schemes.periodicGridInner_forwardDiff_poincare"]
challenge: "Challenges.NumericsBase.Schemes.PeriodicGridPoincare"
task: "SCHEMES-PERIODIC-GRID-SBP-POINCARE"
sources: []
authored_by: ["claude"]
---

## Statement

Let $N\ge2$ and let $y:\mathbb Z/N\to\mathbb R$ satisfy $\sum_{i\in\mathbb Z/N}y_i=0$. With the forward difference $D_+$, the inner product $\langle\cdot,\cdot\rangle_h$ and the spectral gap $\lambda_{1,N}=4N^2\sin^2(\pi/N)$ of [[Periodic-Grid-Difference-Operators]], on the grid with mesh $h=1/N$,
$$
\lambda_{1,N}\,\|y\|_h^2\le\|D_+y\|_h^2,
$$
that is $\lambda_{1,N}\,\langle y,y\rangle_h\le\langle D_+y,D_+y\rangle_h$. By [[Periodic-Grid-Summation-By-Parts]], $\|D_+y\|_h^2=\langle y,-D_-D_+y\rangle_h$.

## Why it matters

It is the discrete analogue of the sharp Poincaré–Wirtinger inequality on the circle, $4\pi^2\int f^2\le\int(f')^2$ for mean-zero $f$ ([[Periodic-C1-Wirtinger-Unit-Period]]). The constant $\lambda_{1,N}$ is explicit and, by [[Periodic-Grid-Spectral-Gap]], is at least $16$ for every $N\ge2$ and tends to $4\pi^2$, so a uniform discrete Poincaré inequality holds with the constant $16$ and the sharp constant is recovered in the limit.

## Proof idea

The discrete Fourier transform $\hat y_k=\sum_jy_j\bar\zeta^{jk}$ with $\zeta=e^{2\pi i/N}$ satisfies Plancherel, $\sum_k|\hat y_k|^2=N\sum_j y_j^2$, and the transform of the difference $y_{j+1}-y_j$ is $(\zeta^k-1)\hat y_k$, with $|\zeta^k-1|^2=4\sin^2(\pi k/N)$. The mean-zero hypothesis kills the mode $k=0$, and for $1\le k\le N-1$ one has $\sin(\pi k/N)\ge\sin(\pi/N)$. So $\sum_j(y_{j+1}-y_j)^2\ge4\sin^2(\pi/N)\sum_jy_j^2$, and multiplying by $N$ gives the claim. The Fourier argument is carried out on the type with $N$ elements and the integers up to $N-1$, and transported to the grid by the ring isomorphism between them.

## Fidelity

No printed source states this in this form: it is the standard discrete Poincaré inequality for the periodic second difference, whose eigenvalues are $4N^2\sin^2(\pi k/N)$; it is a project lemma. The Lean statement is exactly the displayed one, with the hypotheses $2\le N$ and the sum of $y$ equal to zero, on the grid with $N$ elements, which is nonempty for $N\ge2$. For $N=1$ the grid is a point and the mean-zero hypothesis forces $y=0$, so the inequality is trivial but is outside the statement, as $\lambda_{1,1}=0$ there. The proof was adapted from a private formalization and re-indexed from the type with $N$ elements to the grid.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.Schemes.PeriodicGridPoincare`

**Lean:** `NumericsBase.Schemes.periodicGridInner_forwardDiff_poincare`, in `NumericsBase.Schemes.PeriodicGridPoincare`

```lean
NumericsBase.Schemes.periodicGridInner_forwardDiff_poincare {N : ℕ} [NeZero N] (hN : 2 ≤ N)
  (y : ZMod N → ℝ) (hy : ∑ i, y i = 0) :
  NumericsBase.Schemes.periodicGridGap N * NumericsBase.Schemes.periodicGridInner N y y ≤
    NumericsBase.Schemes.periodicGridInner N (NumericsBase.Schemes.periodicForwardDiff N y)
      (NumericsBase.Schemes.periodicForwardDiff N y)
```

**Proof record:** [[Periodic-Grid-Discrete-Poincare.proof]]

## Lean dependencies

- [[Periodic-Grid-Difference-Operators]]
<!-- generated:end -->
