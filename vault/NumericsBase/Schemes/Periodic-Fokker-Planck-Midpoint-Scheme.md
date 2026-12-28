---
type: "theorem"
title: "Adjointness, mass conservation, positivity and moment balances of the periodic Fokker-Planck midpoint scheme"
summary: "The periodic centred Fokker-Planck operator is the adjoint of the linearized HJB operator and has zero column sums; a midpoint step conserves mass, preserves nonnegativity under the Peclet and CFL conditions, and balances the first and second moments when the midpoint density vanishes at nodes 0 and -1; the 2-D Strang splitting conserves mass and nonnegativity."
tags: ["numerics", "finite-differences", "fokker-planck", "project-lemma"]
aliases: []
lean: ["NumericsBase.Schemes.periodicFPMatrix_mulVec", "NumericsBase.Schemes.periodicCentralDiff_laplacian_quad_interior", "NumericsBase.Schemes.periodicFPOp_adjoint", "NumericsBase.Schemes.sum_periodicFPOp", "NumericsBase.Schemes.sum_col_periodicFPMatrix", "NumericsBase.Schemes.IsPeriodicFPMidpointStep.mass_eq", "NumericsBase.Schemes.IsPeriodicFPMidpointStep.half_nonneg", "NumericsBase.Schemes.IsPeriodicFPMidpointStep.nonneg", "NumericsBase.Schemes.periodicGridViscosity_peclet", "NumericsBase.Schemes.IsPeriodicFPMidpointStep.firstMoment_balance", "NumericsBase.Schemes.IsPeriodicFPMidpointStep.secondMoment_balance", "NumericsBase.Schemes.IsPeriodicStrangStep2D.mass_eq", "NumericsBase.Schemes.IsPeriodicStrangStep2D.nonneg", "NumericsBase.Schemes.periodicFPMidpointStep_witness_positive", "NumericsBase.Schemes.periodicFPMidpointStep_witness_moments"]
challenge: "Challenges.NumericsBase.Schemes.PeriodicFokkerPlanck"
task: "SCHEMES-PERIODIC-FP-MIDPOINT"
sources: []
authored_by: ["claude"]
---

## Statement

With the definitions of [[Periodic-Fokker-Planck-Scheme]], let $N\ge1$, let $h,\Delta t$ be real, let $\nu,b,m^0,m^{1/2},m^1:\mathbb Z/N\to\mathbb R$, and let $(m^0,m^{1/2},m^1)$ be a midpoint step of length $\Delta t$. The scheme is meant for $h\ne0$ and $\Delta t\ne0$; where an item below allows $h=0$ or $\Delta t=0$, it uses the convention of [[Periodic-Fokker-Planck-Scheme]] that a quotient by $0$ is $0$, so that at $h=0$ every operator and matrix below is $0$ and every mass is $0$.

1. **Adjointness.** For every real $h$ (for $h=0$ both sides are $0$) and all $U,m$: $\sum_iU_i(L_{FP}m)_i=\sum_i(L_{HJB}U)_im_i$. Hence $\sum_i(L_{FP}m)_i=0$, and every column sum of the matrix of $L_{FP}$ is $0$, and the matrix applied to $m$ is $L_{FP}m$.
2. **Mass.** If $\Delta t\ne0$, then $h\sum_im^1_i=h\sum_im^0_i$, for every real $h$ (for $h=0$ both sides are $0$). Without $\Delta t\ne0$ it fails: a step of length $0$ does not tie $m^1$ to $m^0$.
3. **Positivity.** Let $h>0$, $\Delta t>0$, and $h|b_j|/2\le\nu_j$ for every $j$ (Péclet condition; it holds for $\nu_j=\max(\nu,h|b_j|/2)$). If $m^0\ge0$, then $m^{1/2}\ge0$. If moreover $\Delta t\,\nu_j/h^2\le1$ for every $j$ (CFL condition), then $m^1\ge0$.
4. **Moments.** For $h\ne0$ and every node $i\ne0,-1$ (the exactness of $D^c$ and $\Delta_h$ on $x$ and $x^2$): $D^cx=1$, $\Delta_hx=0$, $D^c(x^2)_i=2x_i$, $\Delta_h(x^2)_i=2$. Let $h\ne0$, $\Delta t\ne0$ and **assume $m^{1/2}_0=0$ and $m^{1/2}_{-1}=0$**. Then, with $\bar X=h\sum_ix_im_i$,
$$\frac{\bar X^1-\bar X^0}{\Delta t}=h\sum_ib_im^{1/2}_i,\qquad \frac h{\Delta t}\sum_ix_i^2(m^1_i-m^0_i)=2h\sum_i(\nu_i+x_ib_i)m^{1/2}_i.$$
5. **Strang splitting.** For a Strang step on $(\mathbb Z/N)^2$ with $h\ne0$, $\Delta t\ne0$: $h^2\sum_{ij}m^1_{ij}=h^2\sum_{ij}m^0_{ij}$. If $h,\Delta t>0$, $m^0\ge0$, and each of the three substeps satisfies the Péclet condition $h|b|/2\le\nu$ and the CFL condition (with its own step length, $\Delta t/2$ or $\Delta t$) at every node, then $m^1\ge0$.

## Why it matters

These are the discrete counterparts of the properties of the Fokker–Planck equation on the torus: duality with the linearized HJB equation, conservation of probability, positivity, and the evolution of the mean and the second moment, which let a numerical scheme for a mean field game inherit the structure of the continuous system. Compare the monotone schemes of [[Upwind-Scheme-Monotone]]. The positivity of the midpoint value rests on the matrix lemmas [[Zmatrix-Comparison-Principle]] and [[Zmatrix-Invertible-Inverse-Nonneg]].

## Proof idea

Adjointness is a shift of the summation index on $\mathbb Z/N$, and the zero sum is adjointness with $U\equiv1$. Summing the step gives the mass. The matrix $A=I+\frac{\Delta t}2\,\mathrm{matrix}(L_{FP})$ satisfies $Am^{1/2}=m^0$; under the Péclet condition its off-diagonal entries are $\le0$, and its column sums are $1$. The transpose is therefore a Z-matrix with margin $1$, so it has an inverse with nonnegative entries, hence so does $A$, and $m^{1/2}=A^{-1}m^0\ge0$. Then $m^1=m^{1/2}-\frac{\Delta t}2L_{FP}m^{1/2}$ is a combination of $m^{1/2}_{i-1},m^{1/2}_i,m^{1/2}_{i+1}$ whose coefficients $\frac{\Delta t}2(\nu_{i\pm1}/h^2\mp b_{i\pm1}/2h)$ and $1-\Delta t\,\nu_i/h^2$ are nonnegative under the Péclet and CFL conditions. For the moments, $m^1-m^0=-\Delta tL_{FP}m^{1/2}$, adjointness moves $L_{FP}$ onto $x$ or $x^2$, and the exactness at interior nodes evaluates $L_{HJB}$; the two wrap-around nodes carry the hypothesis. The Strang steps are applied one after the other, the columns and the rows being independent steps.

## Fidelity

No printed source states these results in this form: this is a project lemma, collecting standard properties of the scheme.

1. The Statement prints every hypothesis of the Lean. In items 1 and 2 the grid has $N\ge1$ nodes (`[NeZero N]`), there is no condition on $h$, and $\Delta t\ne0$ is assumed in item 2 only. For $h\ne0$ these are the ordinary finite-difference identities. For $h=0$ the Lean definitions make every stencil, operator and matrix entry $0$ and every mass $0$ (a quotient by $0$ is $0$), so items 1 and 2 then hold trivially, as identities between zeros; they say nothing about finite differences at $h=0$.
2. **The boundary hypothesis of item 4.** The node $x_i=x_{\min}+h\,i_{\mathrm{val}}$ is not periodic, so $D^c$ and $\Delta_h$ are exact on $x$ and $x^2$ only at the nodes $i\ne0,-1$, whose neighbours $i\pm1$ have representatives $i_{\mathrm{val}}\pm1$. At the nodes $0$ and $-1$ the neighbour wraps around and exactness fails, so the balances hold only when $m^{1/2}$ vanishes there. This is the hypothesis `hbnd` of the Lean and is not implied by the other hypotheses.
3. Junk values: the positivity statements need $h>0$ and $\Delta t>0$, so that the divisions are genuine, and item 4 assumes $h\ne0$ and $\Delta t\ne0$. For $N=1$ the nodes $0$ and $-1$ coincide.
4. Vacuity check, two witnesses, proved in Lean (`periodicFPMidpointStep_witness_positive`, `periodicFPMidpointStep_witness_moments`). First, on $\mathbb Z/5$ with $h=1$, $\Delta t=1/4$, $\nu=1$, $b=0$ (so the Péclet condition holds and $\Delta t\,\nu/h^2=1/4\le1$) and the midpoint density $(1,2,4,2,1)/10$, the step has $m^0,m^1$ strictly positive, $m^1\ne m^0$, and both of mass $1$. Second, with $h=1$, $\Delta t=1/4$, $\nu=b=1$, $x_{\min}=-2$ and $m^{1/2}=\delta_2$, which vanishes at the nodes $0$ and $-1$, the step satisfies the boundary hypothesis of item 4, the first-moment change over $\Delta t$ is $1$ and the second-moment balance has left side $2$, so the balances are not trivial.
5. Misprints: none, as no source is cited.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.Schemes.PeriodicFokkerPlanck`

**Lean:** `NumericsBase.Schemes.periodicFPMatrix_mulVec`, in `NumericsBase.Schemes.PeriodicFokkerPlanck`

```lean
NumericsBase.Schemes.periodicFPMatrix_mulVec {N : ℕ} [NeZero N] (h : ℝ) (ν b m : ZMod N → ℝ) :
  (NumericsBase.Schemes.periodicFPMatrix h ν b).mulVec m = NumericsBase.Schemes.periodicFPOp h ν b m
```

**Proof record:** [[Periodic-Fokker-Planck-Midpoint-Scheme.proof]]

## Lean dependencies

- [[Periodic-Fokker-Planck-Scheme]]
<!-- generated:end -->
