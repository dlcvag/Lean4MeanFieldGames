---
type: "definition"
title: "Sobolev spaces $W^{1,p}$, $W^{1,p}_0$ and $W^{k,p}$ on open sets"
summary: "The project's names for TauCeti's Sobolev spaces on an open set Ω: W^{1,p}(Ω) as value and weak gradient in L^p, its closed subspace W^{1,p}_0(Ω) of limits of test functions, and W^{k,p}(Ω)."
tags: ["analysis", "sobolev-spaces", "interface"]
aliases: []
lean: ["AnalysisBase.Sobolev.W1p", "AnalysisBase.Sobolev.w1p0Submodule", "AnalysisBase.Sobolev.Wkp"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["claude"]
---

## Statement

Let $E$ be a finite-dimensional real inner product space, $\mu$ an additive Haar measure on $E$,
$\Omega\subseteq E$ open and $1\le p\le\infty$.

1. $W^{1,p}(\Omega)$ is the space of $u\in L^p(\Omega)$ having a weak gradient
   $\nabla u\in L^p(\Omega;E)$, that is,
   $\int_\Omega u\,\partial_v\varphi\,d\mu=-\int_\Omega\langle\nabla u,v\rangle\varphi\,d\mu$ for
   every $v\in E$ and every smooth $\varphi$ with compact support in $\Omega$. It is stored as the
   pair $(u,\nabla u)$, with the norm of that pair in $L^p$.
2. $W^{1,p}_0(\Omega)$ is the closure in $W^{1,p}(\Omega)$ of the smooth functions with compact
   support in $\Omega$, a closed subspace.
3. $W^{k,p}(\Omega)$ is built by order: $W^{0,p}(\Omega)=L^p(\Omega)$, $W^{1,p}(\Omega)$ as above,
   and each further order adds the weak derivative, in $L^p$, of the highest derivative of the
   previous order.

## Why it matters

These are the spaces in every statement about Sobolev functions on general open sets: boundary
values in the Sobolev sense, extension and embeddings on Lipschitz domains, and integration by parts
with zero boundary values.

## Behaviour

Each space is a real Banach space, and $W^{1,p}_0(\Omega)$ is closed in $W^{1,p}(\Omega)$. The
value and gradient of $u$ are elements of $L^p$, so equalities between them hold almost everywhere.
$W^{1,p}_0(\Omega)$ needs no regularity or boundedness of $\Omega$.

## Fidelity

These are restatements through the interface layer: `AnalysisBase.Sobolev.W1p`,
`AnalysisBase.Sobolev.w1p0Submodule` and `AnalysisBase.Sobolev.Wkp`, in
`AnalysisBase.Interface.Sobolev.WholeSpace`, are abbreviations for TauCeti's `TauCeti.W1p`,
`TauCeti.w1p0Submodule` and `TauCeti.Wkp`, from TauCeti at revision
`1f9b4414105d86e487a4ac4c3d3397076a44d0d2` (files `TauCeti/Analysis/Sobolev/W1p/Basic.lean`,
`W1p/Zero.lean` and `Wkp/Basic.lean`). Nothing is defined here beyond the abbreviation.

Evans, *Partial Differential Equations*, 2nd ed., §5.2.2, defines $W^{k,p}(U)$ on p. 258 as the
locally summable functions with weak derivatives of order at most $k$ in $L^p(U)$, and
$W^{k,p}_0(U)$ on p. 259 as the closure of $C^\infty_c(U)$ in $W^{k,p}(U)$. Here $u$ is assumed in
$L^p$ from the start, which is the same as Evans's requirement for the zeroth derivative. The norm is
the $L^p$ norm of the pair $(u,\nabla u)$ with the Euclidean norm on $E$, rather than Evans's sum
over multi-indices. The two are equivalent. The higher-order space records the full iterated weak
derivative rather than each partial derivative separately. The measure is any additive Haar measure,
which for $E=\mathbb R^n$ is a constant multiple of Lebesgue measure.

The setting, any finite-dimensional real inner product space $E$ with any additive Haar measure
$\mu$ in place of $\mathbb R^n$ with Lebesgue measure, is the generalization the owner allowed on 25
November 2026 for the Sobolev spaces reached through the TauCeti interface, recorded in
`docs/SPEC_CHANGES.md` under "owner ruling on the setting of the TauCeti Sobolev spaces". Such an
$E$ is $\mathbb R^n$ with some inner product, and $\mu$ is a constant multiple of Lebesgue measure,
so nothing mathematical changes.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Sobolev.W1p`, in `AnalysisBase.Interface.Sobolev.WholeSpace`

```lean
AnalysisBase.Sobolev.W1p.{u_1} {E : Type u_1} [MeasurableSpace E] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (mu : MeasureTheory.Measure E)
  [mu.IsAddHaarMeasure] (Omega : TopologicalSpace.Opens E) (p : ENNReal) [Fact (1 ≤ p)] :
  Submodule ℝ ↥(TauCeti.Sobolev1JetLp mu Omega p)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
