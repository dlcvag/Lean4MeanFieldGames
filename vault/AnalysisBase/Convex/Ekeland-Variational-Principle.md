---
type: "theorem"
title: "Ekeland's variational principle"
summary: "A lower semicontinuous function bounded below has a strict minimizer after a small distance perturbation."
tags: ["analysis", "convexity", "variational-principles"]
aliases: []
lean: ["AnalysisBase.Convex.ekeland_variational_principle", "AnalysisBase.Convex.ekeland_variational_principle_real"]
challenge: "Challenges.AnalysisBase.Convex.Ekeland"
sources: ["Ekeland"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $(X,d)$ be a complete metric space. Let $f:X\to[-\infty,+\infty]$ be
lower semicontinuous and proper in the sense of [[Proper-Function]]: it never takes the
value $-\infty$ and is finite somewhere. Suppose that there is $m\in\mathbb R$ with
$m\le f(x)$ for every $x\in X$. For every $\varepsilon>0$ and every $u\in X$ satisfying
$$
f(u)\le\inf_{x\in X}f(x)+\varepsilon,
$$
there is $v\in X$ such that
$$
f(v)\le f(u),\qquad d(u,v)\le1,\qquad
f(v)+\varepsilon d(u,v)\le f(u),
$$
and
$$
f(v)< f(w)+\varepsilon d(v,w)\qquad\text{for every }w\in X\setminus\{v\}.
$$

The real-valued form is also proved: for every lower semicontinuous
$\varphi:X\to\mathbb R$ bounded below, every $\varepsilon>0$, and every $u\in X$,
there is $v\in X$ such that
$$
\varphi(v)+\varepsilon d(u,v)\le\varphi(u),\qquad
\varphi(v)<\varphi(w)+\varepsilon d(v,w)
\quad\text{for every }w\in X\setminus\{v\}.
$$

## Why it matters

The distance perturbation replaces an approximate minimizer by an exact strict minimizer
of a nearby functional, without compactness or convexity. It gives [[Caristi-Fixed-Point]]
and [[Almost-Critical-Minimizing-Sequence]].

## Proof idea

For the real-valued form, use the closed sets
$S(x)=\{z:\varphi(z)+\varepsilon d(x,z)\le\varphi(x)\}$.
Starting at $u$, choose successive points almost minimizing $\varphi$ on these nested
sets, with errors tending to zero. The distance estimates make the sequence Cauchy;
completeness and lower semicontinuity put its limit $v$ in every set. The vanishing
errors force $S(v)=\{v\}$, giving strict minimality.

For the extended-real form, restrict to the closed sublevel set
$\{x:f(x)\le f(u)\}$. Properness, the real lower bound and the approximate-minimum
hypothesis make both $f(u)$ and the infimum finite, so $f$ is real-valued on this
complete subspace. Apply the real-valued form there and use the approximate-minimum
hypothesis to obtain $d(u,v)\le1$.
Points outside the sublevel set satisfy the strict inequality directly.

## Fidelity

Ekeland and Témam (1999), Chapter I, Section 6.2, Theorem 6.1, printed pp. 29–30,
equations (6.8)–(6.10), is the source for the extended-real statement. Lean uses a
complete metric space in place of the book's Banach space and fixes the distance
parameter at $\lambda=1$. The book states strict perturbed minimality as a singleton
intersection of the epigraph with a cone; Lean writes the corresponding inequality
for every $w\ne v$. Lean also records the combined descent estimate
$f(v)+\varepsilon d(u,v)\le f(u)$, which appears in the book's proof.
The book's finite-infimum hypothesis is expressed through `IsProper` and a real
lower bound. The codomain is `EReal`, with properness excluding an everywhere-infinite
function and values $-\infty$. No convexity is assumed.

The complete-metric-space setting also appears in Ekeland (1974), *On the
Variational Principle*, Theorem 1.1, printed p. 324; its proof gives the combined
descent estimate in equation (1.18), printed p. 326. The companion real-valued
theorem allows an arbitrary starting point $u$, without the approximate-minimum
hypothesis, and concludes combined descent and strict perturbed minimality without
a unit distance bound. Both variants are recorded in this note and in the challenge.
The 1974 article has no key in the project's bibliography and is therefore omitted
from `sources`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Ekeland`

**Lean:** `AnalysisBase.Convex.ekeland_variational_principle`, in `AnalysisBase.Convex.Ekeland`

```lean
AnalysisBase.Convex.ekeland_variational_principle.{u_1} {X : Type u_1} [MetricSpace X]
  [CompleteSpace X] (f : X → EReal) (hf : AnalysisBase.Convex.IsProper f)
  (hlsc : LowerSemicontinuous f) (hbdd : ∃ m, ∀ (x : X), ↑m ≤ f x) {ε : ℝ} (hε : 0 < ε) {u : X}
  (hu : f u ≤ (⨅ x, f x) + ↑ε) :
  ∃ v,
    f v ≤ f u ∧
      dist u v ≤ 1 ∧ f v + ↑(ε * dist u v) ≤ f u ∧ ∀ (w : X), w ≠ v → f v < f w + ↑(ε * dist v w)
```

**Proof record:** [[Ekeland-Variational-Principle.proof]]

## Lean dependencies

- [[Proper-Function]]
<!-- generated:end -->
