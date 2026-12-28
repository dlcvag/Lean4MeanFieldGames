---
type: "definition"
title: "The Hölder space $C^{0,\\alpha}(X; Y)$ with the supremum-plus-seminorm norm"
summary: "The project's name for TauCeti's Banach space of bounded continuous α-Hölder functions from a metric space X to a real normed space Y, normed by ‖f‖ = ‖f‖_∞ + [f]_α, with its map to bounded continuous functions and the product induced by a continuous bilinear map."
tags: ["analysis", "holder-spaces", "interface"]
aliases: []
lean: ["AnalysisBase.Holder.HolderSpace", "AnalysisBase.Holder.holderSpace_toBCF", "AnalysisBase.Holder.holderSpace_compBilinear"]
sources: ["GilTru", "evansPartialDifferentialEquations2010"]
authored_by: ["claude", "antigravity"]
---

## Statement

Let $X$ be a metric space, $Y$ a real normed space and $\alpha \ge 0$ a real number.

1. $C^{0,\alpha}(X; Y)$ is the real vector space of bounded continuous functions $f : X \to Y$
   that are $\alpha$-Hölder, that is, for some $C \ge 0$,
   $\|f(x) - f(y)\| \le C\, d(x, y)^\alpha$ for all $x, y \in X$. Its norm is
   $$\|f\| = \|f\|_\infty + [f]_\alpha,$$
   where $\|f\|_\infty = \sup_x \|f(x)\|$ and $[f]_\alpha$ is the least such constant $C$. With
   this norm it is a Banach space.
2. Each $f \in C^{0,\alpha}(X; Y)$ has an underlying bounded continuous function, whose norm is
   $\|f\|_\infty$.
3. A continuous bilinear map $B : G_1 \times G_2 \to G_3$ between real normed spaces induces the
   continuous bilinear map $C^{0,\alpha}(X; G_1) \times C^{0,\alpha}(X; G_2) \to
   C^{0,\alpha}(X; G_3)$, $(f, g) \mapsto (x \mapsto B(f(x), g(x)))$, of norm at most $\|B\|$.

## Why it matters

This is the space of every Hölder estimate in which an operator between Hölder spaces appears:
Schauder estimates, the parabolic Hölder spaces built on it, and products of a Hölder coefficient
with a Hölder function, which item 3 covers (scalar multiplication, matrix–vector products,
inner products).

## Behaviour

The seminorm $[f]_\alpha$ is Mathlib's Hölder norm of $f$, the infimum of the constants $C$ for
which $f$ is $\alpha$-Hölder with constant $C$; it is attained, and it is finite exactly because
$f$ is $\alpha$-Hölder, so it is not a junk value on this space. For $\alpha = 0$ the Hölder
condition says only that $f$ has bounded oscillation, and $[f]_0$ is
$\sup_{x, y}\|f(x) - f(y)\|$. No bound $\alpha \le 1$ is imposed; for $\alpha > 1$ on a connected
open subset of $\mathbb{R}^n$ the space contains only the constants.

## Fidelity

These are restatements through the interface layer, in AnalysisBase.Interface.Holder:
`AnalysisBase.Holder.HolderSpace` is an abbreviation for `TauCeti.HolderSpace`,
`holderSpace_toBCF` for its map to bounded continuous functions, and `holderSpace_compBilinear`
for `ContinuousLinearMap.compHolder₂`, from TauCeti at revision
`1f9b4414105d86e487a4ac4c3d3397076a44d0d2` (files `TauCeti/Analysis/Holder/Normed.lean` and
`TauCeti/Analysis/Holder/Bilinear.lean`). Nothing is defined here beyond the abbreviations. The
norm formula of item 1 is the interface lemma `holderSpace_norm_def`, and the bound $\|B\|$ of
item 3 is `holderSpace_norm_compBilinear_le`.

Gilbarg and Trudinger, §4.1, and Evans, §5.1, define $C^{0,\alpha}$ on a domain of
$\mathbb{R}^n$ with $0 < \alpha \le 1$ and the norm $\|f\|_\infty + [f]_\alpha$, with
$[f]_\alpha = \sup_{x \ne y}|f(x) - f(y)|/|x - y|^\alpha$. Here the domain is any metric space,
the values lie in any real normed space, and $\alpha \ge 0$ is unrestricted; for
$0 < \alpha$ the seminorm is the same supremum. The functions are required to be bounded, which the
books' norm also requires. Neither book was opened for this note (no copy is in `literature/`), so
the section numbers are the ones the interface module's docstring gives.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** pending.

**Lean:** `AnalysisBase.Holder.HolderSpace`, in `AnalysisBase.Interface.Holder`

```lean
AnalysisBase.Holder.HolderSpace.{u_1, u_2} (α : NNReal) (X : Type u_1) (Y : Type u_2)
  [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Type (max u_1 u_2)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
