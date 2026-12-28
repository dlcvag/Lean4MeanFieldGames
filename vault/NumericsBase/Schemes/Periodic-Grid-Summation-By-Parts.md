---
type: "theorem"
title: "Summation by parts on the periodic grid"
summary: "On the periodic grid with mesh 1/N the forward and backward differences commute, are adjoint up to sign for the discrete L2 inner product, and D_-D_+ is the three-point Laplacian."
tags: ["numerics", "finite-differences", "project-lemma"]
aliases: []
lean: ["NumericsBase.Schemes.periodicBackwardDiff_forwardDiff_comm", "NumericsBase.Schemes.periodicBackwardDiff_forwardDiff_eq_periodicLaplacian", "NumericsBase.Schemes.periodicGridInner_backwardDiff", "NumericsBase.Schemes.periodicGridInner_forwardDiff", "NumericsBase.Schemes.periodicGridInner_neg_laplacian", "NumericsBase.Schemes.periodicGridInner_backwardDiff_self"]
challenge: "Challenges.NumericsBase.Schemes.PeriodicGridPoincare"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

With the forward and backward differences $D_\pm$ and the inner product $\langle\cdot,\cdot\rangle_h$ of [[Periodic-Grid-Difference-Operators]], on the periodic grid $\mathbb Z/N$ with $N\ge1$ and mesh $h=1/N$, for all grid functions $y,z$:

1. $D_-D_+y=D_+D_-y$ (this holds for every $N$);
2. $D_-D_+y$ is the three-point second difference with mesh $h=1/N$, $(D_-D_+y)_i=(y_{i+1}-2y_i+y_{i-1})/h^2$, that is $\Delta_hy$ of [[Periodic-Fokker-Planck-Scheme]];
3. $\langle y,D_-z\rangle_h=-\langle D_+y,z\rangle_h$ and $\langle y,D_+z\rangle_h=-\langle D_-y,z\rangle_h$;
4. $\langle y,-D_-D_+y\rangle_h=\|D_+y\|_h^2$;
5. $\|D_-y\|_h=\|D_+y\|_h$, in the form $\langle D_-y,D_-y\rangle_h=\langle D_+y,D_+y\rangle_h$.

## Why it matters

Summation by parts is the discrete integration by parts on the circle, with no boundary term. It makes $-D_-D_+$ a symmetric nonnegative operator, which is the first step of the discrete Poincaré inequality [[Periodic-Grid-Discrete-Poincare]] and of every energy estimate for the periodic schemes.

## Proof idea

Both differences are finite linear combinations of shifts, and the sum over the periodic grid is invariant under the shift $i\mapsto i+1$ (a reindexing by a bijection). So $\sum_iy_iz_{i-1}=\sum_iy_{i+1}z_i$, which gives (3) from the definitions. Items (1) and (2) are algebra, (4) follows from (3) with $z=D_+y$, and (5) from (4), (1) and (3).

## Fidelity

No printed source states these in this form: it is the standard summation-by-parts calculus on a periodic grid, a project lemma. The Lean statements are those displayed. Items (2) to (5) are stated for every $N\ge1$ (the inner product needs the grid to be a nonempty finite set), and in (2) for the specific mesh $1/N$, so the quotient by $h^2$ is an ordinary one. Item (1) is stated for every $N$, since no sum is involved. In (4) the second difference is the composite of the backward difference after the forward difference.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.Schemes.PeriodicGridPoincare`

**Lean:** `NumericsBase.Schemes.periodicBackwardDiff_forwardDiff_comm`, in `NumericsBase.Schemes.PeriodicGridPoincare`

```lean
NumericsBase.Schemes.periodicBackwardDiff_forwardDiff_comm {N : ℕ} (y : ZMod N → ℝ) :
  NumericsBase.Schemes.periodicBackwardDiff N (NumericsBase.Schemes.periodicForwardDiff N y) =
    NumericsBase.Schemes.periodicForwardDiff N (NumericsBase.Schemes.periodicBackwardDiff N y)
```

**Proof record:** [[Periodic-Grid-Summation-By-Parts.proof]]

## Lean dependencies

- [[Periodic-Fokker-Planck-Scheme]]
- [[Periodic-Grid-Difference-Operators]]
<!-- generated:end -->
