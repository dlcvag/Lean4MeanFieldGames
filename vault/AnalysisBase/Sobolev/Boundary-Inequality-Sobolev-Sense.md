---
type: "definition"
title: "Inequalities on the boundary in the sense of Sobolev spaces"
summary: "For 1 ≤ p < ∞, u ≤ k on ∂Ω means (u − k)⁺ ∈ W^{1,p}_0(Ω), and on the relatively open portion ∂Ω ∩ B, for B open, it means ζ(u − k)⁺ ∈ W^{1,p}_0(Ω) for every nonnegative smooth ζ with compact support in B. For p = ∞ the same two conditions are defined but are not boundary conditions."
tags: ["analysis", "sobolev-spaces", "boundary-values"]
aliases: []
lean: ["AnalysisBase.Sobolev.BoundaryLE", "AnalysisBase.Sobolev.BoundaryLEOn"]
sources: ["GilTru"]
authored_by: ["claude"]
---

## Statement

Let $E$ be a finite-dimensional real inner product space with an additive Haar measure $\mu$,
let $\Omega\subseteq E$ be open, let $1\le p\le\infty$, let $u\in W^{1,p}(\Omega)$ and let
$k\in\mathbb R$. No boundedness or boundary regularity of $\Omega$ is assumed.

Two conditions are defined for every such $p$:

1. (global) there is $w\in W^{1,p}_0(\Omega)$ with $w=(u-k)^+$ almost everywhere in $\Omega$;
2. (local, for an open set $B\subseteq E$) for every $\zeta\in C^\infty(E)$ with compact support,
   $\operatorname{supp}\zeta\subseteq B$ and $\zeta\ge0$, there is $w\in W^{1,p}_0(\Omega)$ with
   $w=\zeta\,(u-k)^+$ almost everywhere in $\Omega$.

For $1\le p<\infty$, condition 1 is read as $u\le k$ **on $\partial\Omega$ in the sense of
$W^{1,p}(\Omega)$**, and condition 2 as $u\le k$ **on the relatively open portion
$\partial\Omega\cap B$ in the sense of $W^{1,p}(\Omega)$**. For $p=\infty$ no boundary reading
is claimed: the two conditions say that $(u-k)^+$, resp. $\zeta(u-k)^+$, lies in the closure of
the test functions in $W^{1,\infty}(\Omega)$, which also requires $C^1$ regularity inside
$\Omega$ (see Behaviour).

Here $W^{1,p}_0(\Omega)$ is the closure in $W^{1,p}(\Omega)$ of the smooth functions with compact
support in $\Omega$, and $\operatorname{supp}\zeta$ is the closed support.

The Sobolev spaces are those of [[Sobolev-Spaces-Open-Sets]].

## Why it matters

Boundary conditions for weak sub- and supersolutions, maximum principles and boundary De Giorgi
estimates are stated with these relations. They need no trace operator, no surface measure and no
regularity of $\partial\Omega$, so estimates proved with them hold on arbitrary open sets. Their
calculus is [[Boundary-Inequality-Calculus]] and [[W1p0-Cutoff-Restriction]], resting on
[[W1p0-Domination]].

## Behaviour

`AnalysisBase.Sobolev.boundaryLEOn_univ_iff` proves, for every $1\le p\le\infty$, that on a
bounded open set the two definitions agree when $B$ is the whole space. For $p<\infty$ only,
`AnalysisBase.Sobolev.boundaryLEOn_of_subset` proves that the portion relation holds at every level
when $B\subseteq\Omega$, so it constrains only boundary points, and `BoundaryLEOn.of_ae_le`, `.add`
and `.mono` prove it is stable under majorization, sums, raising the level and shrinking $B$.
`BoundaryLEOn.smul` (nonnegative multiples) holds for every $p$.

At $p=\infty$ both definitions also constrain $u$ inside $\Omega$, so they are not conditions on
the boundary alone. $W^{1,\infty}_0(\Omega)$ is the closure of the smooth compactly supported
functions in the $W^{1,\infty}$ norm, and so contains only $C^1$ functions. On $\Omega=(-2,2)$ with
$k=0$, the tent $u(x)=\max(0,1-|x|)$ is Lipschitz and vanishes near $\partial\Omega$, yet $u\le0$
on $\partial\Omega$ fails in the sense of definition 1, and in the sense of definition 2 with
$B=(-\tfrac32,\tfrac32)$, whose portion $\partial\Omega\cap B$ is empty: $(u-k)^+=u$ has a corner.
So the reading "u ≤ k on the boundary" is exact only for $p<\infty$; at $p=\infty$ the
definitions add $C^1$ regularity of $(u-k)^+$ (times the cut-off) in $\Omega$.

## Fidelity

Gilbarg and Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed., §8.1,
p. 179, define, for $u\in W^{1,2}(\Omega)$, $u\le0$ on $\partial\Omega$ by
$u^+\in W^{1,2}_0(\Omega)$, and $u\le k$ by applying this to $u-k$; definition 1 is that for every
$p$. In §8.10, p. 202, they define $u\le0$ on a set $T$ by requiring $u^+$ to be a
$W^{1,2}(\Omega)$-limit of functions in $C^1_0(\overline\Omega\setminus T)$. Definition 2 is a
cut-off form of the same idea for the relatively open portion $\partial\Omega\cap B$: it asks nothing
away from $B$, and near a point of $\partial\Omega\cap B$ it asks, for $p<\infty$, that $(u-k)^+$ have zero
boundary values. It is
not literally the definition of §8.10, which is stated for a subset of the closure and uses
approximation, and the equivalence of the two is not part of this note. The sign condition
$\zeta\ge0$ loses nothing when $B$ is open, since a signed $\zeta$ is $\zeta\eta$ with $\eta\ge0$
smooth, equal to $1$ on $\operatorname{supp}\zeta$ and supported in $B$, and $W^{1,p}_0(\Omega)$ is
stable under multiplication by smooth bounded functions with bounded gradient.

Both definitions ask for an element of $W^{1,p}_0(\Omega)$ whose value agrees almost everywhere with
the displayed function, so they apply without first showing that $(u-k)^+$ or $\zeta(u-k)^+$ is in
$W^{1,p}(\Omega)$ (when $\Omega$ has infinite measure and $k<0$, $(u-k)^+$ need not be in
$L^p(\Omega)$). The Sobolev spaces are TauCeti's `TauCeti.W1p` and `TauCeti.w1p0Submodule`, reached
through `AnalysisBase.Interface.Sobolev.WholeSpace`; `TauCeti.W1p.value` is the $L^p$ class of the
function.

The setting, any finite-dimensional real inner product space $E$ with any additive Haar measure
$\mu$ in place of $\mathbb R^n$ with Lebesgue measure, is the generalization the owner allowed on 25
November 2026 for the Sobolev spaces reached through the TauCeti interface, recorded in
`docs/SPEC_CHANGES.md` under "owner ruling on the setting of the TauCeti Sobolev spaces". Such an
$E$ is $\mathbb R^n$ with some inner product, and $\mu$ is a constant multiple of Lebesgue measure,
so nothing mathematical changes.

$B$ is required to be open (it is an element of `Opens E`), by the owner's decision of 25 November
2026 recorded in `docs/SPEC_CHANGES.md`. Without that, definition 2 would say nothing for a set with
empty interior, since every smooth function whose closed support lies in such a set is $0$: on
$\Omega=(0,1)$ with $p=2$, $u=1$, $k=0$ and $B=\{0\}$ it would hold although $u$ has boundary value
$1$ at $0$. Every relatively open part of $\partial\Omega$ is $\partial\Omega\cap B$ for some open
$B$, so nothing is lost; a single boundary point, which §8.10 allows, is not covered. Ladyzhenskaya and Ural'tseva, *Linear and Quasilinear Elliptic Equations* (1968), use boundary inequalities on portions of the boundary in their local estimates; that book is not in `literature/`, so its wording could not be checked.
Definition 1 on an unbounded $\Omega$ is also a condition at
infinity: on $\Omega=\mathbb R$ with $u=0$ and $k=-1$, $(u-k)^+=1$ is not in $L^2(\mathbb R)$, so
definition 1 fails although $\partial\Omega$ is empty. It is the boundary condition of Gilbarg and
Trudinger only for bounded $\Omega$, or for $k\ge0$, and only for $p<\infty$ (see Behaviour).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Sobolev.BoundaryLE`, in `AnalysisBase.Spec.Sobolev.BoundaryInequality`

```lean
AnalysisBase.Sobolev.BoundaryLE.{u_1} {E : Type u_1} [MeasurableSpace E] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : MeasureTheory.Measure E}
  [mu.IsAddHaarMeasure] {Omega : TopologicalSpace.Opens E} {p : ENNReal} [Fact (1 ≤ p)]
  (u : ↥(AnalysisBase.Sobolev.W1p mu Omega p)) (k : ℝ) : Prop
```

## Lean dependencies

- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
