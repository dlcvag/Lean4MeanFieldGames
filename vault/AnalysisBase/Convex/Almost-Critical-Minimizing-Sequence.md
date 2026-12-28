---
type: "theorem"
title: "An almost-critical minimizing sequence"
summary: "A Gâteaux-differentiable lower semicontinuous function bounded below on a Banach space admits a minimizing sequence with vanishing derivative norm."
tags: ["analysis", "convexity", "variational-principles"]
aliases: []
lean: ["AnalysisBase.Convex.almost_critical_minimizing_sequence"]
challenge: "Challenges.AnalysisBase.Convex.Ekeland"
sources: ["Ekeland"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $E$ be a real Banach space, and let $E^*$ be its continuous real dual, equipped
with the operator norm. Let $f:E\to\mathbb R$ be lower semicontinuous and bounded
below, and let $f':E\to E^*$ satisfy
$$
\left.\frac{d}{dt}f(x+tv)\right|_{t=0}=f'(x)(v)
\qquad\text{for all }x,v\in E,
$$
where the derivative is the ordinary two-sided real derivative. Then there is a
sequence $(u_n)_{n\in\mathbb N}$ in $E$ such that
$$
f(u_n)\longrightarrow\inf_{x\in E}f(x),\qquad
\Vert f'(u_n)\Vert_{E^*}\longrightarrow0
\quad\text{as }n\to\infty.
$$

## Why it matters

It provides minimizing sequences that also approximately satisfy the first-order
optimality condition. Such sequences are a starting point for existence arguments
when an additional compactness condition is available.

## Proof idea

For each $n$, choose a point with value less than
$\inf_E f+\varepsilon_n$, where $\varepsilon_n=1/(n+1)$, and apply the real-valued
[[Ekeland-Variational-Principle]] with slope $\varepsilon_n$.
The resulting point $u_n$ still has value between $\inf_E f$ and
$\inf_E f+\varepsilon_n$.
Apply perturbed minimality along $u_n+tv$, divide by $t>0$, and let $t$ tend to zero.
Using both $v$ and $-v$ gives
$|f'(u_n)(v)|\le\varepsilon_n\Vert v\Vert$, hence
$\Vert f'(u_n)\Vert_{E^*}\le\varepsilon_n$. Both claimed limits follow.

## Fidelity

This is a sequential consequence of Ekeland and Témam (1999), Chapter I,
Section 6.2, Corollary 6.1, printed p. 30, equations (6.14)–(6.17), with the
derivative estimate explained in equations (6.11)–(6.13) on the same page.
The corollary gives a point near a prescribed $\varepsilon$-minimizer with derivative
norm at most $\sqrt{\varepsilon}$; Lean concludes existence of a minimizing sequence
and convergence of the derivative norms, without retaining a prescribed starting
sequence or a proximity estimate in the conclusion.

Gâteaux differentiability is expressed by `HasDerivAt` along every real line,
with the derivative supplied as a continuous linear functional in `StrongDual`.
The book's Definition 5.2, equation (5.11), printed p. 23, uses right directional
limits. Lean's two-sided derivative condition is equivalent here, by applying the
right-limit condition also in direction $-v$ and using linearity. The dual norm is
the operator norm. No continuity of the map $x\mapsto f'(x)$ and no Fréchet
differentiability are assumed. Lower semicontinuity is a separate
hypothesis, as in the source; directional differentiability does not replace it.
Boundedness below and the nonemptiness of a Banach space ensure that the real
infimum represented by `sInf (Set.range f)` is finite.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Ekeland`

**Lean:** `AnalysisBase.Convex.almost_critical_minimizing_sequence`, in `AnalysisBase.Convex.Ekeland`

```lean
AnalysisBase.Convex.almost_critical_minimizing_sequence.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (f' : E → StrongDual ℝ E)
  (hlsc : LowerSemicontinuous f) (hbdd : BddBelow (Set.range f))
  (hderiv : ∀ (x v : E), HasDerivAt (fun t => f (x + t • v)) ((f' x) v) 0) :
  ∃ u,
    Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (sInf (Set.range f))) ∧
      Filter.Tendsto (fun n => ‖f' (u n)‖) Filter.atTop (nhds 0)
```

**Proof record:** [[Almost-Critical-Minimizing-Sequence.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
