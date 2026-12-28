---
type: "theorem"
title: "Poincaré's inequality on $W^{1,p}_0(\\Omega)$ for $\\Omega$ in a slab"
summary: "If Ω lies in a slab {a ≤ x_i ≤ b} and 1 ≤ p ≤ ∞, every u in W^{1,p}_0(Ω) satisfies ‖u‖_p ≤ (b − a)‖∇u‖_p; in particular this holds for every bounded open Ω."
tags: ["analysis", "sobolev-spaces", "poincare-inequality"]
aliases: ["Corollary 9.19 of Brezis", "Poincare's inequality"]
lean: ["AnalysisBase.Sobolev.w1p0_norm_value_le_gradient_of_subset_slab", "AnalysisBase.Sobolev.w1p0_norm_value_le_gradient_of_isBounded"]
challenge: "Challenges.AnalysisBase.Sobolev.BrezisSobolevWholeSpace"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be open, let $1\le p\le\infty$, let $i\in\{1,\dots,n+1\}$ and
$a\le b$ be such that $a\le x_i\le b$ for every $x\in\Omega$. Then every
$u\in W^{1,p}_0(\Omega)$ ([[Sobolev-Spaces-Open-Sets]]) satisfies
$$\|u\|_{L^p(\Omega)}\le (b-a)\,\|\nabla u\|_{L^p(\Omega)} .$$
Consequently, for every bounded open $\Omega\subseteq\mathbb R^{n+1}$ and $1\le p\le\infty$ there is a
constant $C$ with
$$\|u\|_{L^p(\Omega)}\le C\,\|\nabla u\|_{L^p(\Omega)}\qquad\text{for all }u\in W^{1,p}_0(\Omega),$$
which is Brezis's Corollary 9.19; the proof takes $i=1$ and $[a,b]=[-R,R]$ for a ball of radius $R$
containing $\Omega$, so $C=2R$.

## Why it matters

It makes $\|\nabla u\|_{L^p}$ a norm on $W^{1,p}_0(\Omega)$ equivalent to the Sobolev norm, which is
what coercivity of the Dirichlet form needs in the variational treatment of the Dirichlet problem
(Brezis, Section 9.5). It complements the $C^1$ form [[Poincare-Bounded-Support-C1]].

## Proof idea

For a test function $\varphi\in C^\infty_c(\Omega)$, extended by zero, the fundamental theorem of
calculus in the $x_i$ direction gives $|\varphi(x)|\le\int_a^b|\partial_i\varphi|$ along each line,
hence $\|\varphi\|_p\le(b-a)\|\partial_i\varphi\|_p\le(b-a)\|\nabla\varphi\|_p$. The set of
elements of $W^{1,p}(\Omega)$ satisfying the inequality is closed and contains the test functions, so
it contains their closure $W^{1,p}_0(\Omega)$ (this is how TauCeti proves it, and it covers
$p=\infty$). The slab hypothesis cannot be dropped: on the whole space no such inequality holds.

## Fidelity

Source: Brezis (2011), Section 9.4, Corollary 9.19, printed p. 290. Differences:

- **Domain.** Brezis assumes $\Omega$ bounded and open. The first Lean theorem assumes only that
  $\Omega$ lies in a slab, which is weaker, so it is more general; the second is exactly Brezis's
  bounded case, derived from the first with $C=2R$.
- **Remark 21.** Brezis's Remark 21 (printed p. 290) says that Poincaré's inequality "remains true
  if $\Omega$ has a bounded projection on some axis", which is the slab hypothesis; the Lean
  statement is that remark, with the explicit constant $b-a$.
- **Range of $p$.** Brezis has $1\le p<\infty$; Lean has $1\le p\le\infty$.
- **Constant.** Lean's constant is $b-a$, explicit; Brezis says only that $C$ depends on $\Omega$
  and $p$.
- **Setting.** `EuclideanSpace ℝ (Fin (n + 1))` with Lebesgue measure, so $N=n+1\ge1$.
- **Consequences stated by Brezis.** That $\|\nabla u\|_p$ is a norm equivalent to $\|u\|_{W^{1,p}}$
  and the scalar product on $H^1_0$ are consequences and are not separate targets.

The Lean statement is `AnalysisBase.Sobolev.poincare_w1p0_of_subset_slab`, restated in the module
`AnalysisBase.Sobolev.BrezisCrosswalk` under a name that doesn't clash with the interface's.

**Junk values and vacuity.** Both sides are norms of elements of $L^p(\Omega)$ and of the
$L^p$ space of vector fields, so there are no junk values. The hypotheses are satisfiable (a
bounded $\Omega$) and the conclusion has content, since $b-a$ may be small.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BrezisSobolevWholeSpace`

**Lean:** `AnalysisBase.Sobolev.w1p0_norm_value_le_gradient_of_subset_slab`, in `AnalysisBase.Sobolev.BrezisCrosswalk`

```lean
AnalysisBase.Sobolev.w1p0_norm_value_le_gradient_of_subset_slab {n : ℕ}
  {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))} {p : ENNReal} [Fact (1 ≤ p)]
  {i : Fin (n + 1)} {a b : ℝ} (hab : a ≤ b) (hOmega : ∀ x ∈ ↑Omega, x.ofLp i ∈ Set.Icc a b)
  {u : ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Omega p)}
  (hu : u ∈ AnalysisBase.Sobolev.w1p0Submodule MeasureTheory.volume Omega p) :
  ‖TauCeti.W1p.value u‖ ≤ (b - a) * ‖TauCeti.W1p.gradient u‖
```

**Proof record:** [[Poincare-Inequality-W1p0-Slab.proof]]

## Lean dependencies

- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
