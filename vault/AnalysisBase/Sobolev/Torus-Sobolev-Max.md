---
type: "theorem"
title: "Maxima of torus Sobolev functions"
summary: "The maximum of two torus Sobolev functions is Sobolev, with the derivative of the larger input and the first input's derivative at ties."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.torus_sobolev_max"]
challenge: "Challenges.AnalysisBase.Sobolev.TorusProducts"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "claude", "codex"]
---

## Statement

Let $d$ be a natural number, including $0$, and let $1\le p\le\infty$. Equip
$\mathbb T^d=(\mathbb R/\mathbb Z)^d$ with normalized Haar measure $\mu$ as in
[[Torus-Measure]]. Let $u,v$ belong to the real Sobolev space $W^{1,p}(\mathbb T^d)$
of [[Torus-Sobolev-Space]]. Write $u(x),v(x)$ and
$\partial_i u(x),\partial_i v(x)$ for representatives of their values and
coordinate weak derivatives.

There exists $w\in W^{1,p}(\mathbb T^d)$ such that
$$
w(x)=\max\{u(x),v(x)\}\qquad\text{for }\mu\text{-almost every }x,
$$
and, for each $i\in\{1,\ldots,d\}$,
$$
\partial_i w(x)=
\begin{cases}
\partial_i u(x),&v(x)\le u(x),\\
\partial_i v(x),&u(x) < v(x),
\end{cases}
\qquad\text{for }\mu\text{-almost every }x.
$$

## Why it matters

Closure under maxima permits comparison and truncation arguments for weak periodic
PDE solutions without assuming that the Sobolev functions are smooth or bounded.

## Proof idea

Use the already constructed Sobolev minimum and set $w=-\min(-u,-v)$.
The identity $-\min(-a,-b)=\max(a,b)$ gives its value. Negating the minimum's
coordinate derivative formula gives the displayed branches, including the choice
of the derivative of $u$ on the coincidence set. The minimum construction itself
uses [[Torus-Positive-Part]].

## Fidelity

Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition
(2015), §4.2.2, Theorem 4.4(iii), printed p. 153 (proof pp. 154–155), states the
rules for positive and negative parts and absolute value. The maximum formula is
a corollary, obtained from $\max(u,v)=u+(v-u)^+$, rather than a separately stated
maximum theorem there. Lean implements the equivalent negative-minimum construction.

The source uses open Euclidean sets; this is the periodic adaptation on the unit
torus with Haar measure of mass $1$. It also covers $p=\infty$, beyond the source's
finite range: the positive part, and so the minimum, is available there through the
inclusion $W^{1,\infty}(\mathbb T^d)\subset W^{1,1}(\mathbb T^d)$ on the finite-measure
torus. Lean also
allows $d=0$, with no derivative conditions. The values and weak derivatives are
real $L^p$ classes, whereas Evans–Gariepy, Definition 4.2(iv), printed p. 144,
retains individual function representatives. All displayed identities hold almost
everywhere. The branch
$v\le u$ selects $\partial_i u$ on $\{u=v\}$, exactly as in the formal statement.
The two gradients agree almost everywhere on that set by
[[Torus-Weak-Gradient-Zero-On-Zero-Set]] applied to $u-v$. No essential boundedness
hypothesis or norm estimate is asserted.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusProducts`

**Lean:** `AnalysisBase.Sobolev.torus_sobolev_max`, in `AnalysisBase.Sobolev.TorusProducts`

```lean
AnalysisBase.Sobolev.torus_sobolev_max {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (u v : ↥(AnalysisBase.Sobolev.Torus.W1p d p)) :
  ∃ w,
    (↑↑(AnalysisBase.Sobolev.Torus.value w) =ᵐ[AnalysisBase.Domains.torusMeasure d] fun x =>
        max (↑↑(AnalysisBase.Sobolev.Torus.value u) x) (↑↑(AnalysisBase.Sobolev.Torus.value v) x)) ∧
      ∀ (i : Fin d),
        ↑↑((AnalysisBase.Sobolev.Torus.gradient i) w) =ᵐ[AnalysisBase.Domains.torusMeasure d]
          fun x =>
          if
              ↑↑(AnalysisBase.Sobolev.Torus.value v) x ≤
                ↑↑(AnalysisBase.Sobolev.Torus.value u) x then
            ↑↑((AnalysisBase.Sobolev.Torus.gradient i) u) x
          else ↑↑((AnalysisBase.Sobolev.Torus.gradient i) v) x
```

**Proof record:** [[Torus-Sobolev-Max.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
