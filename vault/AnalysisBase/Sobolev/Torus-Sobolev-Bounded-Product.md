---
type: "theorem"
title: "Products of bounded torus Sobolev functions"
summary: "The product of two essentially bounded torus Sobolev functions is again Sobolev and essentially bounded, with the usual weak product rule."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_sobolev_bounded_product"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusProducts"
sources: ["evansgariepy2015", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude", "codex"]
---

## Statement

Let $d$ be a natural number, including $0$, and let $1\le p\le\infty$. Equip
$\mathbb T^d=(\mathbb R/\mathbb Z)^d$ with normalized Haar measure $\mu$ as in
[[Torus-Measure]]. Let $u,v$ belong to the real Sobolev space $W^{1,p}(\mathbb T^d)$
of [[Torus-Sobolev-Space]], and suppose their values are essentially bounded:
$u,v\in L^\infty(\mathbb T^d,\mu)$. Write $u(x),v(x)$ and
$\partial_i u(x),\partial_i v(x)$ for representatives of their values and
coordinate weak derivatives.

There exists $w\in W^{1,p}(\mathbb T^d)$ with $w\in L^\infty(\mathbb T^d,\mu)$ such that
$$
w(x)=u(x)v(x)\qquad\text{for }\mu\text{-almost every }x,
$$
and, for each $i\in\{1,\ldots,d\}$,
$$
\partial_i w(x)=u(x)\partial_i v(x)+v(x)\partial_i u(x)
\qquad\text{for }\mu\text{-almost every }x.
$$

## Why it matters

This gives closure under multiplication of $W^{1,p}\cap L^\infty$ on the torus.
It allows bounded Sobolev factors in nonlinear weak formulations and energy estimates.

## Proof idea

Approximate $v$ by smooth periodic convolutions converging in $W^{1,p}$ and bounded
uniformly by its essential supremum. Take a subsequence converging almost everywhere
and multiply by $u$, using [[Torus-Sobolev-Smooth-Multiplier]]. Dominated convergence
handles the approximate multipliers times the fixed value and gradient of $u$;
boundedness of $u$ handles the converging gradients of $v$. Closedness of the
weak-gradient graph gives the limiting product and its derivatives. The product of
the two essential bounds gives essential boundedness of its value. The Lean proof runs this
argument at $p=1$ and transfers it to every $p\le\infty$: the torus has measure $1$, so
$u,v\in W^{1,1}(\mathbb T^d)$, the case $p=1$ gives the weak derivative identity, and
the essential bounds on $u$ and $v$ put the product and its derivatives in $L^p$.

## Fidelity

Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition
(2015), §4.2.2, Theorem 4.4(i), printed p. 153 (proof p. 154), and Brezis,
*Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011),
§9.1, Proposition 9.4, printed p. 269 (proof pp. 269–270), give the product rule
for bounded Sobolev functions on open Euclidean sets. This result adapts it to the
unit torus with normalized Haar measure and periodic weak derivatives.

The exponent range $1\le p\le\infty$ includes the endpoint $p=\infty$, as Brezis does,
beyond the finite range of Evans–Gariepy; the endpoint is proved through the inclusion
$W^{1,\infty}(\mathbb T^d)\subset W^{1,1}(\mathbb T^d)$ on the finite-measure torus. The dimension may be $0$, when the derivative
conditions are empty. Lean's essential boundedness hypotheses and conclusion use
membership in $L^\infty$ for the real value representatives, not boundedness of the
gradients or pointwise bounds everywhere. The conclusion packages the product and
its coordinate weak derivatives as a Sobolev element and identifies them almost
everywhere. Evans–Gariepy, Definition 4.2(iv), printed p. 144, instead retains
individual function representatives without identifying functions equal almost
everywhere. No numerical norm estimate is part of this declaration.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusProducts`

**Lean:** `AnalysisBase.Sobolev.torus_sobolev_bounded_product`, in `AnalysisBase.Sobolev.TorusProducts`

```lean
AnalysisBase.Sobolev.torus_sobolev_bounded_product {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (u v : ↥(AnalysisBase.Sobolev.Torus.W1p d p))
  (hu :
    MeasureTheory.MemLp ↑↑(AnalysisBase.Sobolev.Torus.value u) ⊤
      (AnalysisBase.Domains.torusMeasure d))
  (hv :
    MeasureTheory.MemLp ↑↑(AnalysisBase.Sobolev.Torus.value v) ⊤
      (AnalysisBase.Domains.torusMeasure d)) :
  ∃ w,
    MeasureTheory.MemLp ↑↑(AnalysisBase.Sobolev.Torus.value w) ⊤
        (AnalysisBase.Domains.torusMeasure d) ∧
      (↑↑(AnalysisBase.Sobolev.Torus.value w) =ᵐ[AnalysisBase.Domains.torusMeasure d] fun x =>
          ↑↑(AnalysisBase.Sobolev.Torus.value u) x * ↑↑(AnalysisBase.Sobolev.Torus.value v) x) ∧
        ∀ (i : Fin d),
          ↑↑((AnalysisBase.Sobolev.Torus.gradient i) w) =ᵐ[AnalysisBase.Domains.torusMeasure d]
            fun x =>
            ↑↑(AnalysisBase.Sobolev.Torus.value u) x *
                ↑↑((AnalysisBase.Sobolev.Torus.gradient i) v) x +
              ↑↑(AnalysisBase.Sobolev.Torus.value v) x *
                ↑↑((AnalysisBase.Sobolev.Torus.gradient i) u) x
```

**Proof record:** [[Torus-Sobolev-Bounded-Product.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
