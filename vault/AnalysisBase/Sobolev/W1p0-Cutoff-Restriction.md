---
type: "theorem"
title: "Restriction of a cut-off W^{1,p}_0 function to a smaller open set"
summary: "If w ∈ W^{1,p}_0(Ω) and ζ is smooth with compact support in an open V, then ζw restricted to Ω ∩ V lies in W^{1,p}_0(Ω ∩ V); hence boundary inequalities in the Sobolev sense pass to Ω ∩ V."
tags: ["analysis", "sobolev-spaces", "boundary-values", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.exists_mem_w1p0Submodule_inf_of_tsupport_subset", "AnalysisBase.Sobolev.BoundaryLEOn.restrict"]
challenge: "Challenges.AnalysisBase.Sobolev.BoundaryInequality"
sources: ["GilTru"]
authored_by: ["claude"]
---

## Statement

Let $E$ be a finite-dimensional real inner product space with an additive Haar measure, let
$\Omega,V\subseteq E$ be open and let $1\le p\le\infty$.

1. If $w\in W^{1,p}_0(\Omega)$ and $\zeta\in C^\infty(E)$ has compact support contained in $V$,
   then some element of $W^{1,p}_0(\Omega\cap V)$ equals $\zeta w$ almost everywhere in
   $\Omega\cap V$.
2. If $B\subseteq E$ is open and $u\in W^{1,p}(\Omega)$ satisfies $u\le k$ on the relatively
   open portion $\partial\Omega\cap B$ in the sense of
   $W^{1,p}(\Omega)$ ([[Boundary-Inequality-Sobolev-Sense]]), then the restriction of $u$ to
   $\Omega\cap V$ satisfies $u\le k$ on $\partial(\Omega\cap V)\cap(B\cap V)$ in the sense of
   $W^{1,p}(\Omega\cap V)$.

The Sobolev spaces are those of [[Sobolev-Spaces-Open-Sets]], and restriction to a smaller open set is that of [[Sobolev-Restriction-Open-Sets]].

## Why it matters

Local boundary estimates are proved on $\Omega\cap V$, for instance on $\Omega\cap B_R(x_0)$ with
$x_0\in\partial\Omega$. Item 2 carries a boundary condition on $\Omega$ to such pieces without a
trace. The new boundary $\Omega\cap\partial V$ is harmless because the cut-off vanishes there.

## Proof idea

The functions $w\in W^{1,p}(\Omega)$ for which the claim of item 1 holds form a closed set, since
multiplication by $\zeta$ and restriction are continuous and $W^{1,p}_0(\Omega\cap V)$ is closed.
It contains every smooth $\varphi$ with compact support in $\Omega$, because $\zeta\varphi$ is then
smooth with compact support in $\Omega\cap V$. So it contains the closure $W^{1,p}_0(\Omega)$. For
item 2, given $\zeta\ge0$ with compact support in $B\cap V$, take $w\in W^{1,p}_0(\Omega)$ equal to
$\zeta(u-k)^+$, and a cut-off $\eta$ with compact support in $V$ and $\eta=1$ on the support of
$\zeta$. Item 1 applied to $\eta$ and $w$ gives an element of $W^{1,p}_0(\Omega\cap V)$ equal to
$\eta\zeta(u-k)^+=\zeta(u-k)^+$.

## Fidelity

Gilbarg and Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed., §8.10,
p. 202, use boundary inequalities on portions of the boundary for local estimates; the passage to
$\Omega\cap V$ in item 2 is the step that makes them local, and is not stated there as a separate
result. The cut-off is required to have compact support in $V$, not merely in the closure of $V$.
Both items hold for every $1\le p\le\infty$: the proof uses only that multiplication by $\zeta$ and
restriction are continuous and send test functions to test functions.

The setting, any finite-dimensional real inner product space $E$ with any additive Haar measure
$\mu$ in place of $\mathbb R^n$ with Lebesgue measure, is the generalization the owner allowed on 25
November 2026 for the Sobolev spaces reached through the TauCeti interface, recorded in
`docs/SPEC_CHANGES.md` under "owner ruling on the setting of the TauCeti Sobolev spaces". Such an
$E$ is $\mathbb R^n$ with some inner product, and $\mu$ is a constant multiple of Lebesgue measure,
so nothing mathematical changes.

This note is a project lemma: no source in `literature/` prints its statements in this form, and the
sources named above are where its ingredients come from, not statements of it.

Ladyzhenskaya and Ural'tseva, *Linear and Quasilinear Elliptic Equations* (1968), use boundary inequalities on portions of the boundary in their local estimates; that book is not in `literature/`, so its wording could not be checked.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BoundaryInequality`

**Lean:** `AnalysisBase.Sobolev.exists_mem_w1p0Submodule_inf_of_tsupport_subset`, in `AnalysisBase.Sobolev.BoundaryInequality`

```lean
AnalysisBase.Sobolev.exists_mem_w1p0Submodule_inf_of_tsupport_subset.{u_1} {E : Type u_1}
  [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] {mu : MeasureTheory.Measure E} [mu.IsAddHaarMeasure]
  {Omega : TopologicalSpace.Opens E} {p : ENNReal} [Fact (1 ≤ p)] {V : TopologicalSpace.Opens E}
  {w : ↥(AnalysisBase.Sobolev.W1p mu Omega p)}
  (hw : w ∈ AnalysisBase.Sobolev.w1p0Submodule mu Omega p) {ζ : E → ℝ} (hζ : ContDiff ℝ (↑⊤) ζ)
  (hζc : HasCompactSupport ζ) (hζV : tsupport ζ ⊆ ↑V) :
  ∃ w' ∈ AnalysisBase.Sobolev.w1p0Submodule mu (Omega ⊓ V) p,
    ↑↑(TauCeti.W1p.value w') =ᵐ[mu.restrict ↑(Omega ⊓ V)] fun x => ζ x * ↑↑(TauCeti.W1p.value w) x
```

**Proof record:** [[W1p0-Cutoff-Restriction.proof]]

## Lean dependencies

- [[Boundary-Inequality-Sobolev-Sense]]
- [[Sobolev-Restriction-Open-Sets]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
