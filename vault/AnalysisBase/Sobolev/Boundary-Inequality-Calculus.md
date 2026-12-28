---
type: "theorem"
title: "Calculus of boundary inequalities in the Sobolev sense"
summary: "u ≤ k on the relatively open portion ∂Ω ∩ B in the Sobolev sense is stable under majorization, sums, nonnegative multiples, raising the level and shrinking B; it holds at every level when B ⊆ Ω; for bounded Ω and B the whole space it is (u − k)⁺ ∈ W^{1,p}_0(Ω)."
tags: ["analysis", "sobolev-spaces", "boundary-values", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.BoundaryLEOn.of_ae_le", "AnalysisBase.Sobolev.BoundaryLEOn.add", "AnalysisBase.Sobolev.BoundaryLEOn.smul", "AnalysisBase.Sobolev.BoundaryLEOn.mono", "AnalysisBase.Sobolev.boundaryLEOn_of_subset", "AnalysisBase.Sobolev.boundaryLEOn_univ_iff"]
challenge: "Challenges.AnalysisBase.Sobolev.BoundaryInequality"
task: "SOBOLEV-BOUNDARY-INEQUALITY"
sources: ["GilTru"]
authored_by: ["claude"]
---

## Statement

Let $E$ be a finite-dimensional real inner product space with an additive Haar measure, let
$\Omega\subseteq E$ be open, let $u,v\in W^{1,p}(\Omega)$, $k,l\in\mathbb R$ and $B,B'\subseteq E$
open. Write $u\le_B k$ for "$u\le k$ on the relatively open portion $\partial\Omega\cap B$ in the sense of $W^{1,p}(\Omega)$", as
in [[Boundary-Inequality-Sobolev-Sense]]. Then:

1. (majorization, $p<\infty$) if $u\le v$ a.e. in $\Omega$ and $v\le_B k$, then $u\le_B k$;
2. (sums, $p<\infty$) if $u\le_B k$ and $v\le_B l$, then $u+v\le_B k+l$;
3. (multiples, any $p$) if $u\le_B k$ and $c\ge0$, then $cu\le_B ck$;
4. (level and portion, $p<\infty$) if $u\le_B k$, $k\le l$ and $B'\subseteq B$, then
   $u\le_{B'} l$;
5. (interior, $p<\infty$) if $B\subseteq\Omega$, then $u\le_B k$ for every $k$;
6. (whole boundary, any $p$) if $\Omega$ is bounded, then $u\le_E k$ holds exactly when some
   $w\in W^{1,p}_0(\Omega)$ equals $(u-k)^+$ a.e., that is, when $u\le k$ on $\partial\Omega$ in
   the sense of $W^{1,p}(\Omega)$.

The Sobolev spaces are those of [[Sobolev-Spaces-Open-Sets]].

## Why it matters

These are the manipulations used in boundary estimates for weak subsolutions: comparing with a
larger function, adding boundary data, rescaling, and truncating at a higher level, as in the
boundary versions of De Giorgi's method. Item 5 shows that the relation is a condition at boundary
points only, and item 6 identifies it with the classical definition.

## Proof idea

For a nonnegative smooth $\zeta$ with compact support in $B$, the function $\zeta(u-k)^+$ is the
value of an element of $W^{1,p}(\Omega)$ (write it as $\zeta(u-k\chi)^+$ with $\chi$ a smooth
cut-off equal to $1$ near the support of $\zeta$). Items 1, 2 and 4 follow from
[[W1p0-Domination]] and the pointwise inequalities $0\le\zeta(u-k)^+\le\zeta(v-k)^+$,
$\zeta(u+v-k-l)^+\le\zeta(u-k)^++\zeta(v-l)^+$ and $\zeta(u-l)^+\le\zeta(u-k)^+$. Item 3 is
$\zeta(cu-ck)^+=c\,\zeta(u-k)^+$. In item 5, $\zeta(u-k)^+$ vanishes outside a compact subset of
$\Omega$, so it lies in $W^{1,p}_0(\Omega)$. In item 6 take $\zeta=1$ on $\overline\Omega$ for one
direction, and for the other use that $W^{1,p}_0(\Omega)$ is stable under multiplication by smooth
functions that are bounded with bounded gradient.

## Fidelity

Gilbarg and Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed., §8.1,
p. 179, introduce the relation for $p=2$ on the whole boundary and note that other inequalities
"follow naturally"; items 1 to 4 are the rules this uses, which the book does not list, and
items 5 and 6 are not stated there either. The restriction $p<\infty$ in items 1, 2 and 4 is
needed, since [[W1p0-Domination]] fails at $p=\infty$: with $v$ and $u=\min(v,\tfrac12)$ as
there and a cut-off equal to $1$ near the support of $v$, item 1 fails, and $(v-\tfrac12)^+$ has a
corner, so item 4 fails. Item 5 needs it too, since at $p=\infty$ a Lipschitz function with compact
support in $\Omega$ and a corner is not in $W^{1,\infty}_0(\Omega)$. Items 3 and 6 hold for every
$p$. In item 6
the whole space plays the role of a neighbourhood of $\partial\Omega$, and boundedness of $\Omega$
is used to find $\zeta\in C^\infty_c$ equal to $1$ on $\overline\Omega$.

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

**Lean:** `AnalysisBase.Sobolev.BoundaryLEOn.of_ae_le`, in `AnalysisBase.Sobolev.BoundaryInequality`

```lean
AnalysisBase.Sobolev.BoundaryLEOn.of_ae_le.{u_1} {E : Type u_1} [MeasurableSpace E]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  {mu : MeasureTheory.Measure E} [mu.IsAddHaarMeasure] {Omega : TopologicalSpace.Opens E}
  {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {u v : ↥(AnalysisBase.Sobolev.W1p mu Omega p)} {k : ℝ}
  {B : TopologicalSpace.Opens E}
  (huv : ∀ᵐ (x : E) ∂mu.restrict ↑Omega, ↑↑(TauCeti.W1p.value u) x ≤ ↑↑(TauCeti.W1p.value v) x)
  (hv : AnalysisBase.Sobolev.BoundaryLEOn v k B) : AnalysisBase.Sobolev.BoundaryLEOn u k B
```

**Proof record:** [[Boundary-Inequality-Calculus.proof]]

## Lean dependencies

- [[Boundary-Inequality-Sobolev-Sense]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
