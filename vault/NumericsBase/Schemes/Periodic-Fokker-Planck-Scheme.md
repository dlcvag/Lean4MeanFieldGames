---
type: "definition"
title: "Periodic centred finite-difference Fokker-Planck scheme with a midpoint step"
summary: "On the periodic grid Z/N with mesh h, the centred and second differences give the linearized HJB operator, its adjoint the Fokker-Planck operator, the midpoint (Crank-Nicolson) time step, the discrete moments and the two-dimensional Strang splitting."
tags: ["numerics", "finite-differences", "fokker-planck", "project-lemma"]
aliases: []
lean: ["NumericsBase.Schemes.periodicCentralDiff", "NumericsBase.Schemes.periodicLaplacian", "NumericsBase.Schemes.periodicGridViscosity", "NumericsBase.Schemes.periodicHJBOp", "NumericsBase.Schemes.periodicFPOp", "NumericsBase.Schemes.periodicFPMatrix", "NumericsBase.Schemes.periodicGridNode", "NumericsBase.Schemes.periodicMass", "NumericsBase.Schemes.periodicFirstMoment", "NumericsBase.Schemes.periodicSecondMoment", "NumericsBase.Schemes.IsPeriodicFPMidpointStep", "NumericsBase.Schemes.periodicMass2D", "NumericsBase.Schemes.IsPeriodicStrangStep2D"]
sources: []
authored_by: ["claude"]
---

## Statement

Let $N\ge1$, let $h$ be the mesh, and index grid functions $U,m:\mathbb Z/N\to\mathbb R$ periodically. Put
$$(D^cU)_i=\frac{U_{i+1}-U_{i-1}}{2h},\qquad (\Delta_hU)_i=\frac{U_{i+1}-2U_i+U_{i-1}}{h^2}.$$
For grid functions $\nu,b$ the **linearized HJB operator** and the **Fokker–Planck operator** are
$$(L_{HJB}U)_i=-\nu_i(\Delta_hU)_i-b_i(D^cU)_i,\qquad (L_{FP}m)_i=-\Delta_h(\nu m)_i+D^c(bm)_i,$$
and $L_{FP}$ has a matrix whose column $j$ carries the coefficients of $m_j$. The **stabilized viscosity** is $\max(\nu,h|b|/2)$.

A **midpoint step** of length $\Delta t$ from $m^0$ to $m^1$ with midpoint $m^{1/2}$ is a triple with $m^{1/2}=(m^0+m^1)/2$ and $(m^1-m^0)/\Delta t+L_{FP}m^{1/2}=0$ at every node.

The grid node is $x_i=x_{\min}+h\,i_{\mathrm{val}}$, with $i_{\mathrm{val}}\in\{0,\dots,N-1\}$ the representative of $i$; so $x$ is not periodic. The **discrete mass, first moment and second moment** are $h\sum_im_i$, $h\sum_ix_im_i$ and $h\sum_ix_i^2m_i$. On $(\mathbb Z/N)^2$ the mass is $h^2\sum_{i,j}m_{ij}$, and a **Strang step** is a midpoint step of length $\Delta t/2$ in the first coordinate on each column, one of length $\Delta t$ in the second coordinate on each row, and a second one of length $\Delta t/2$ in the first coordinate on each column, each with its own coefficients $\nu,b$.

**The intended regime and the value at zero.** The scheme is meant for a mesh $h\ne0$ and a step $\Delta t\ne0$ (in practice $h>0$ and $\Delta t>0$), where every quotient above is an ordinary one. The Lean definitions are total and use the convention that a quotient by $0$ is $0$. For $h=0$ this makes $D^cU$, $\Delta_hU$, $L_{HJB}U$, $L_{FP}m$ and every entry of the matrix of $L_{FP}$ equal to $0$, and the masses and moments, being $h$ (or $h^2$) times a sum, equal to $0$. For $\Delta t=0$ the term $(m^1-m^0)/\Delta t$ is $0$, so a "step" of length $0$ only requires $m^{1/2}=(m^0+m^1)/2$ and $L_{FP}m^{1/2}=0$, and does not tie $m^1$ to $m^0$: with $N=3$, $h=1$, $\nu=b=0$, $m^0\equiv0$, $m^{1/2}\equiv1$ and $m^1\equiv2$ it is a step of length $0$ whose mass jumps from $0$ to $6$. These values are an extension of the scheme, not finite differences; [[Periodic-Fokker-Planck-Midpoint-Scheme]] says which of its results assume $h\ne0$ or $\Delta t\ne0$.

## Why it matters

It is the standard structure-preserving scheme for the Fokker–Planck equation $m_t-\Delta(\nu m)+\operatorname{div}(bm)=0$ on the torus: its properties are in [[Periodic-Fokker-Planck-Midpoint-Scheme]]. It is the adjoint of the centred scheme for the linearized HJB equation, a relative of the monotone schemes of [[Upwind-Scheme]].

## Behaviour

The matrix of $L_{FP}$ has zero column sums, which gives mass conservation for a step with $\Delta t\ne0$. For $h>0$, under the Péclet condition $h|b|/2\le\nu$ its off-diagonal entries are nonpositive, and for $\Delta t>0$ this makes the midpoint value $m^{1/2}$ nonnegative whenever $m^0$ is. The endpoint $m^1$ is nonnegative only under the CFL condition $\Delta t\,\nu/h^2\le1$ as well, and the Péclet condition alone does not give it: with $N=3$, $h=1$, $\Delta t=10$, $\nu=1$, $b=0$ and $m^0=(1,0,0)$, the step has $m^{1/2}=(3/8,5/16,5/16)\ge0$ but $m^1=(-1/4,5/8,5/8)$.

## Fidelity

No printed source states this scheme in this form: it is a project construction, the standard centred finite-difference discretization of the Fokker–Planck equation on a periodic grid, recorded here as the setting of [[Periodic-Fokker-Planck-Midpoint-Scheme]].

1. The quotients by $h$ and $\Delta t$ follow the convention described under "The intended regime and the value at zero": outside $h\ne0$, $\Delta t\ne0$ the definitions give the stated values, not finite differences.
2. The node $x_i=x_{\min}+h\,i_{\mathrm{val}}$ uses the representative $i_{\mathrm{val}}\in\{0,\dots,N-1\}$ and is not periodic.
3. The Péclet condition $h|b|/2\le\nu$ is non-strict, and the stabilized viscosity $\max(\nu,h|b|/2)$ meets it with equality where $h|b|/2\ge\nu$.
4. The masses and moments need $N\ge1$ (`[NeZero N]`), so that the sums run over a nonempty finite set.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `NumericsBase.Schemes.periodicCentralDiff`, in `NumericsBase.Spec.Schemes.PeriodicFokkerPlanck`

```lean
NumericsBase.Schemes.periodicCentralDiff {N : ℕ} (h : ℝ) (U : ZMod N → ℝ) (i : ZMod N) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
